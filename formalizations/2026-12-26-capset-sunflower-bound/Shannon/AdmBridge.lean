module

public import Shannon.AdmBalance

@[expose] public section

/-!
# Passing intermediate estimates between parts of the certificate

Only reference numerators and the type of an estimate cross a boundary.
Its uses inside the next program are charged to a fresh local register.
The same real log displacements justify every copy of a given estimate.
-/

namespace Shannon.Adm.Partition
open Tensor Reverse

deriving instance DecidableEq for Tr

abbrev LineData := ℕ × Four ℕ

inductive Label where
  | form (p : Tr ℕ)
  | even (p : Four ℕ)
  | edge (p : Tr ℕ)
  | part (s : Layout) (k : ℕ) (p : LineData)
  | split (s : Layout) (p q : LineData)
  deriving DecidableEq

def refs3 (p : Tr Term) : Tr ℕ := ⟨p.a.ref,p.b.ref,p.c.ref⟩
def refs4 (p : Four Term) : Four ℕ := ⟨p.a.ref,p.b.ref,p.c.ref,p.d.ref⟩

def Linear.label (p : Linear) : LineData := ⟨p.c.ref,refs4 p.l⟩

def Entry.label : Entry → Label
  | .form p => .form (refs3 p)
  | .edge p => .edge (refs3 p)
  | .even p => .even (refs4 p)
  | .part s j p => .part s j p.label
  | .split s p q => .split s p.label q.label

namespace Label

def blank (n : ℕ) : Term := ⟨n,fun _ b => b⟩

def triple (p : Tr ℕ) : Tr Term := ⟨blank p.a,blank p.b,blank p.c⟩
def four (p : Four ℕ) : Four Term := ⟨blank p.a,blank p.b,blank p.c,blank p.d⟩
def line (p : LineData) : Linear := ⟨blank p.1,four p.2⟩

def read : Label → Entry
  | .form p => .form (triple p)
  | .edge p => .edge (triple p)
  | .even p => .even (four p)
  | .part s j p => .part s j (line p)
  | .split s p q => .split s (line p) (line q)

def fetch (i : ℕ) (l : Label) := l.read.store i

end Label

lemma Entry.same_label (e : Entry) (i : ℕ) : e.label.fetch i = e.store i := by
  cases e <;> rfl

lemma Entry.stored (e : Entry) (i : ℕ) : (e.store i).store i = e.store i := by
  cases e <;> rfl

variable {V : Global adm} {x y : ℕ → ℝ} {w : World} {i j k : ℕ}

structure Copies (x y : ℕ → ℝ) (i j : ℕ) : Prop where
  source : i < 2^16
  dest : j < 2^16
  same : ∀ k, k < 16 → row y j k = row x i k

namespace Copies

lemma price (h : Copies x y i j) {p : Term} {u : ℝ} (e : OK x (p.store i k) u)
    (hk : k < 16 := by omega) : OK y (p.store j k) u := by
  refine ⟨e.1,fun hp => ⟨(e.2 hp).1,fun _ n b => ?_⟩⟩
  change (b.use j k n).value y ≤ b.value y + n*p.shift u
  have t := (e.2 hp).2 hp n b
  change (b.use i k n).value x ≤ b.value x + n*p.shift u at t
  rw [Ledger.value_use b x h.source hk] at t
  rw [Ledger.value_use b y h.dest hk,h.same k hk]
  exact add_le_add le_rfl (le_of_add_le_add_left t)

lemma triple (h : Copies x y i j) {p : Tr Term} {u : Tr ℝ} (e : Tracks x (store3 i p) u) :
    Tracks y (store3 j p) u :=
  ⟨h.price e.1,h.price e.2.1,h.price e.2.2⟩

lemma four (h : Copies x y i j) {p : Four Term} {u : Four ℝ}
    (e : Trace4 x (store4 i k p) u) (hk : k+4 ≤ 16 := by omega) :
    Trace4 y (store4 j k p) u :=
  ⟨h.price e.1,h.price e.2.1,h.price e.2.2.1,h.price e.2.2.2⟩

lemma line (h : Copies x y i j) {p : Linear} {u : Linear.Value}
    (e : Linear.Represents x (p.store i k) u) (hk : k+5 ≤ 16 := by omega) :
    Linear.Represents y (p.store j k) u := by
  obtain ⟨a,b,g,f,e⟩ := e
  exact ⟨a,b,h.price g,h.four f,e⟩

lemma right (h : Copies x y i j) {e : Entry} (r : Right V x w (e.store i)) :
    Right V y w (e.store j) := by
  cases e with
  | form p | edge p =>
    obtain ⟨a,g,f⟩ := r
    exact ⟨a,h.triple g,f⟩
  | even p =>
    obtain ⟨a,g,f⟩ := r
    exact ⟨a,h.four g,f⟩
  | part s k p =>
    obtain ⟨a,g,f⟩ := r
    exact ⟨a,h.line g,f⟩
  | split s p q =>
    obtain ⟨a,b,g,l,f⟩ := r
    exact ⟨a,b,h.line g,h.line l,f⟩

end Copies

namespace Table

def Filled (t : Table) :=
  ∀ i, i < 2^10 → let e := t.entries.read empty i 10; e = empty ∨ e.store i = e

lemma filled_nil : Filled .nil := by
  intro i _
  exact Or.inl (Trie.read_nil _ _ _)

variable {t : Table}

lemma Filled.set (h : Filled t) {i : ℕ} (hi : i < 2^10) (e : Entry) :
    Filled (t.set i (e.store i)) := by
  intro j hj
  simp only [Table.set]
  by_cases k : i = j
  · subst j
    rw [Trie.read_modify]
    exact Or.inr (e.stored _)
  · rw [Trie.read_other _ _ _ hi hj k]
    exact h j hj

lemma Filled.run {s : Book} {c : Catalog} {p : Program} (h : Filled p.table) (l : List ℕ) :
    Filled (Partition.run s c p l).table := by
  induction l generalizing p with
  | nil => exact h
  | cons z l ih =>
    exact ih (p := write s c p z) (h.set (Nat.mod_lt _ (by decide)) _)

private lemma empty_store (i : ℕ) : Right V x w (empty.store i) := by
  have e (k : ℕ) : OK x (zero.store i k) 0 := ⟨le_rfl,by intro h; exact (lt_irrefl _ h).elim⟩
  refine ⟨fun _ => 0,?_,fun _ _ => IndexedClass.zero⟩
  exact ⟨0,⟨0,0,0,0⟩,e 0,⟨e 1,e 2,e 3,e 4⟩,by simp [dot4]⟩

lemma Filled.fetch (h : Filled t) (g : t.Safe V x w) (i : ℕ) (hi : i < 2^10) :
    Right V x w ((t.get i).label.fetch i) := by
  rw [Entry.same_label,Table.get,Nat.mod_eq_of_lt (show i < 1024 from hi)]
  rcases h i hi with e|e
  · rw [e]
    exact empty_store i
  · rw [e]
    exact g i hi

end Table

abbrev Store := ℕ → Label

def Known (V : Global adm) (w : World) (a : Store) (n : ℕ) (x : ℕ → ℝ) :=
  ∀ i, i < n → Right V x w ((a i).fetch i)

def Preserves (n : ℕ) (x y : ℕ → ℝ) :=
  Agrees x y ∧ ∀ i, i < n → AgreesAt i x y

lemma Preserves.same (x : ℕ → ℝ) (n : ℕ) : Preserves n x x :=
  ⟨fun _ => rfl,fun _ _ _ _ => rfl⟩

lemma Preserves.chain {m n : ℕ} {z : ℕ → ℝ} (h : Preserves m x y)
    (e : Preserves n y z) (hm : m ≤ n) : Preserves m x z :=
  ⟨fun i => (e.1 i).trans (h.1 i),fun i hi k hk =>
    (e.2 i (hi.trans_le hm) k hk).trans (h.2 i hi k hk)⟩

lemma Known.transfer {m : ℕ} {a : Store} (h : Known V w a m x)
    (hm : m ≤ 2^16) (e : Preserves m x y) : Known V w a m y := by
  intro i hi
  exact Copies.right (e := (a i).read)
    ⟨hi.trans_le hm,hi.trans_le hm,e.2 i hi⟩ (h i hi)

end Shannon.Adm.Partition
