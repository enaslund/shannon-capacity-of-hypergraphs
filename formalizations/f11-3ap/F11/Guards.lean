module

public import F11.Words

/-!
# Guarded suffixes

A tag `11*i + a` denotes words from state i multiplied by a. A guard
forbids a zero sum of three such words. Splitting off a digit of each
word either witnesses a nonzero sum or passes to a new guard.
-/

@[expose] public section
namespace Shannon.F11

abbrev Family := ℕ → Word → Prop
def state (i : ℕ) := i / 11
def coeff (i : ℕ) := i % 11
def scale (a : ℕ) (w : Word) := w.map fun x => (a : F)*x

def mulTag (a i : ℕ) := 11 * state i + a * coeff i % 11

@[simp] theorem state_mulTag (a i : ℕ) : state (mulTag a i) = state i := by
  unfold mulTag state
  omega

@[simp] theorem coeff_mulTag (a i : ℕ) : coeff (mulTag a i) = a * coeff i % 11 := by
  unfold mulTag coeff
  omega

lemma scale_mul (a i : ℕ) (x : Word) :
    scale a (scale (coeff i) x) = scale (coeff (mulTag a i)) x := by
  simp [scale,Function.comp_def,ZMod.natCast_mod,mul_assoc]

lemma scale_one (x : Word) : scale 1 x = x := by simp [scale]

def Reads (S : Family) (i : ℕ) (w : Word) : Prop :=
  ∃ x, S (state i) x ∧ scale (coeff i) x = w

lemma Reads.scale_by {S : Family} {i : ℕ} {x : Word} (h : Reads S i x) (a : ℕ) :
    Reads S (mulTag a i) (scale a x) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨x,by simpa using hx,(scale_mul a i x).symm⟩

abbrev ZeroSum := Each fun x y z => x + y + z = 0

lemma from_ap {x y z : Word} (h : AP x y z) : ZeroSum x (scale 9 y) z := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp_all [AP,ZeroSum,Each,scale]
  | cons a x ih =>
    cases y <;> cases z <;> simp only [AP,Each] at h
    refine ⟨?_,ih h.2⟩
    exact (show ∀ a b c : F, P11 a b c → a + (9 : ℕ)*b + c = 0 by
      unfold P11; decide +kernel) _ _ _ h.1

lemma ZeroSum.swap {x y z : Word} (h : ZeroSum x y z) : ZeroSum y x z := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp_all [Each,ZeroSum]
  | cons a x ih =>
    cases y <;> cases z <;> simp only [ZeroSum,Each] at h ⊢
    exact ⟨by rw [add_comm _ a]; exact h.1, ih h.2⟩

lemma ZeroSum.rot {x y z : Word} (h : ZeroSum x y z) : ZeroSum y z x := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp_all [Each,ZeroSum]
  | cons a x ih =>
    cases y <;> cases z <;> simp only [ZeroSum,Each] at h ⊢
    exact ⟨by rw [add_comm _ a,← add_assoc]; exact h.1, ih h.2⟩

abbrev Triple := ℕ × ℕ × ℕ

def Excludes (S : Family) (g : Triple) : Prop :=
  ∀ ⦃x y z⦄, Reads S g.1 x → Reads S g.2.1 y → Reads S g.2.2 z → ¬ZeroSum x y z

def ordered (i j k : ℕ) : Triple :=
  if i ≤ j then
    if j ≤ k then (i,j,k) else if i ≤ k then (i,k,j) else (k,i,j)
  else if i ≤ k then (j,i,k) else if j ≤ k then (j,k,i) else (k,j,i)

lemma unorder {S : Family} {i j k : ℕ} (h : Excludes S (ordered i j k)) :
    Excludes S (i,j,k) := by
  intro x y z a b c e
  unfold ordered at h
  split_ifs at h
  · exact h a b c e
  · exact h a c b e.rot.rot.swap
  · exact h c a b e.rot.rot
  · exact h b a c e.swap
  · exact h b c a e.rot
  · exact h c b a e.rot.swap

/-- Ten bits per tag. The auxiliary offsets merely suggest a location.
Membership requires checking all three stored tags at that location. -/
structure Table where
  count : ℕ
  modulus : ℕ
  data : ℕ
  offsets : ℕ

def Table.get (t : Table) (i : ℕ) : Triple :=
  let code := t.data >>> (30*i)
  (code >>> 20 &&& 1023,code >>> 10 &&& 1023,code &&& 1023)

def Table.contains (t : Table) (a b c : ℕ) : Bool :=
  let v := ordered a b c
  let k := (v.1 * 1024 + v.2.1) * 1024 + v.2.2
  let j := (k + ((t.offsets >>> (11*(k % t.modulus))) &&& 2047)) % t.count
  decide (j < t.count) && t.get j == v

def Holds (t : Table) (S : Family) : Prop := ∀ i < t.count, Excludes S (t.get i)

lemma Holds.lookup {t : Table} {S : Family} (ht : Holds t S) {a b c : ℕ}
    (h : t.contains a b c = true) : Excludes S (a,b,c) := by
  unfold Table.contains at h
  dsimp only at h
  obtain ⟨hj,he⟩ := Bool.and_eq_true_iff.mp h
  exact unorder (beq_iff_eq.mp he ▸ ht _ (of_decide_eq_true hj))

abbrev Arcs := ℕ → List (ℕ × ℕ)

/-- Write one digit, then continue with the indicated tag. -/
def extend (r : Arcs) (S : Family) : Family :=
  fun i w => ∃ e ∈ r i, ∃ x, Reads S e.2 x ∧ (e.1 : F) :: x = w

private lemma reads_extend {r : Arcs} {S : Family} {i : ℕ} {w : Word}
    (h : Reads (extend r S) i w) :
    ∃ e ∈ r (state i), ∃ x, Reads S (mulTag (coeff i) e.2) x ∧
      ((coeff i * e.1 : ℕ) : F) :: x = w := by
  obtain ⟨_,⟨e,he,x,hx,rfl⟩,rfl⟩ := h
  exact ⟨e,he,_,hx.scale_by _,by simp [scale]⟩

def propagates (r : Arcs) (t : Table) (g : Triple) : Bool :=
  let a := coeff g.1
  let b := coeff g.2.1
  let c := coeff g.2.2
  (r (state g.1)).all fun x => (r (state g.2.1)).all fun y =>
    (r (state g.2.2)).all fun z =>
      (a*x.1 + b*y.1 + c*z.1) % 11 != 0 ||
        t.contains (mulTag a x.2) (mulTag b y.2) (mulTag c z.2)

lemma mod_zero {x y z : ℕ} (h : (x : F) + y + z = 0) : (x+y+z)%11 = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  rw [← ZMod.natCast_eq_zero_iff]
  simpa using h

theorem propagate {t u : Table} {r : Arcs} {S : Family}
    (h : ∀ i < t.count, propagates r u (t.get i) = true)
    (hu : Holds u S) : Holds t (extend r S) := by
  intro i hi x y z hx hy hz e
  obtain ⟨a,ha,_,ha',rfl⟩ := reads_extend hx
  obtain ⟨b,hb,_,hb',rfl⟩ := reads_extend hy
  obtain ⟨c,hc,_,hc',rfl⟩ := reads_extend hz
  have p := h i hi
  simp only [propagates,List.all_eq_true,Bool.or_eq_true, bne_iff_ne] at p
  exact hu.lookup ((p a ha b hb c hc).resolve_left (not_not.mpr (mod_zero e.1))) ha' hb' hc' e.2

end Shannon.F11
