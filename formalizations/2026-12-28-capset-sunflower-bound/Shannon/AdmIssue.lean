module

public import Shannon.AdmRegister

@[expose] public section

/-!
# Numbering the coefficients of an intermediate estimate

At a program step the old expression is charged for all uses collected
at that row. A signed or edge estimate has three coefficients, an even
estimate four, a class estimate five and a pair ten.
-/
namespace Shannon.Adm.Partition
open Tensor Reverse

def store3 (i : ℕ) (p : Tr Term) : Tr Term :=
  ⟨p.a.store i 0,p.b.store i 1,p.c.store i 2⟩

def store4 (i k : ℕ) (p : Four Term) : Four Term :=
  ⟨p.a.store i k,p.b.store i (k+1),p.c.store i (k+2),p.d.store i (k+3)⟩

def Linear.store (i k : ℕ) (p : Linear) : Linear :=
  ⟨p.c.store i k,store4 i (k+1) p.l⟩

def charge3 (p : Tr Term) : Charge :=
  fun d w => p.a.collect 0 d (p.b.collect 1 d (p.c.collect 2 d w))

def charge4 (p : Four Term) (k : ℕ) : Charge :=
  fun d w => p.a.collect k d (p.b.collect (k+1) d (p.c.collect (k+2) d (p.d.collect (k+3) d w)))

def Linear.charge (p : Linear) (k : ℕ) : Charge :=
  fun d w => p.c.collect k d (charge4 p.l (k+1) d w)

def Entry.store (i : ℕ) : Entry → Entry
  | .form p => .form (store3 i p)
  | .edge p => .edge (store3 i p)
  | .even p => .even (store4 i 0 p)
  | .part s j p => .part s j (p.store i 0)
  | .split s p q => .split s (p.store i 0) (q.store i 5)

def Entry.charge : Entry → Charge
  | .form p | .edge p => charge3 p
  | .even p => charge4 p 0
  | .part _ _ p => p.charge 0
  | .split _ p q => fun d w => p.charge 0 d (q.charge 5 d w)

def Entry.settle (e : Entry) (i : ℕ) (w : Ledger) :=
  e.charge (w.fetch i) (w.remove i)

variable {y : ℕ → ℝ} {i k : ℕ}

lemma OK.meter {p : Term} {u : ℝ} (h : OK y p u) (hi : i < 2^16)
    (hk : k < 16 := by omega) :
    Meter y i k (k+1) (fun z => OK z (p.store i k) u) (p.collect k) :=
  (Price.meter h.2 hi hk).map fun _ e => ⟨h.1,e⟩

lemma Tracks.meter {p : Tr Term} {a : Tr ℝ} (h : Tracks y p a) (hi : i < 2^16) :
    Meter y i 0 3 (fun z => Tracks z (store3 i p) a) (charge3 p) :=
  (h.1.meter (k := 0) hi).join <|
    (h.2.1.meter (k := 1) hi).join (h.2.2.meter (k := 2) hi)

lemma Trace4.meter {p : Four Term} {a : Four ℝ} (h : Trace4 y p a) (hi : i < 2^16)
    (hk : k+4 ≤ 16 := by omega) :
    Meter y i k (k+4) (fun z => Trace4 z (store4 i k p) a) (charge4 p k) :=
  (h.1.meter (k := k) hi).join <|
    (h.2.1.meter (k := k+1) hi).join <|
      (h.2.2.1.meter (k := k+2) hi).join (h.2.2.2.meter (k := k+3) hi)

lemma Linear.Represents.meter {p : Linear} {u : Linear.Value}
    (h : Linear.Represents y p u) (hi : i < 2^16) (hk : k+5 ≤ 16 := by omega) :
    Meter y i k (k+5) (fun z => Linear.Represents z (p.store i k) u) (p.charge k) := by
  obtain ⟨b,a,hb,ha,e⟩ := h
  exact ((hb.meter (k := k) hi).join (ha.meter (k := k+1) hi)).map
    fun _ l => ⟨b,a,l.1,l.2,e⟩

theorem Right.settle {V : Global adm} {w : World} {e : Entry}
    (h : Right V y w e) (hi : i < 2^16) :
    ∃ z, Agrees y z ∧ (∀ j, j ≠ i → AgreesAt j z y) ∧
      (∀ u, AgreesAt i z u → Right V u w (e.store i)) ∧
      ∀ b : Ledger, (e.settle i b).value y ≤ b.value z := by
  cases e with
  | form p | edge p =>
    obtain ⟨a,k,l⟩ := h
    apply Meter.close (f := charge3 p) (b := 3) _ hi
    exact (Tracks.meter k hi).map fun _ g => ⟨a,g,l⟩
  | even p =>
    obtain ⟨a,k,l⟩ := h
    apply Meter.close (f := charge4 p 0) (b := 4) _ hi
    exact (Trace4.meter k hi (k := 0)).map fun _ g => ⟨a,g,l⟩
  | part s j p =>
    obtain ⟨a,k,l⟩ := h
    apply Meter.close (f := p.charge 0) (b := 5) _ hi
    exact (Linear.Represents.meter k hi (k := 0)).map fun _ g => ⟨a,g,l⟩
  | split s p q =>
    obtain ⟨a,b,k,l,e⟩ := h
    apply Meter.close (f := fun d u => p.charge 0 d (q.charge 5 d u)) (b := 10) _ hi
    exact ((Linear.Represents.meter k hi (k := 0)).join
      (Linear.Represents.meter l hi (k := 5))).map fun _ g => ⟨a,b,g.1,g.2,e⟩

end Shannon.Adm.Partition
