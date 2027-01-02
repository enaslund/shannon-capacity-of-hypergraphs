module

public import F5Four.Rows

/-!
# Opposite pairs with a shared center

We represent sets of plane progressions by 625-bit natural numbers,
one bit for each initial point and step. Intersection is bitwise AND.
Only the direction from a passing test to a set bit is needed.
-/

@[expose] public section
noncomputable section
namespace Shannon.Four

def scalars : List F := [0, 1, 2, 3, 4]
def units : List F := [1, 2, 3, 4]
def planeList : List Plane := scalars.flatMap fun u => scalars.map fun v => (u, v)

lemma mem_scalars : ∀ u : F, u ∈ scalars := by decide
lemma mem_units : ∀ u : F, u ≠ 0 → u ∈ units := by decide
lemma mem_plane : ∀ y : Plane, y ∈ planeList := by decide +kernel

def scale : Site → F := ![1, 1, 2, 2, 3, 3, 4, 4]

lemma scale_ne : ∀ i, scale i ≠ 0 := by decide

/-- The points are tested after this linear change of coordinates. -/
def sim (s : F) : Plane →+ Plane :=
  let t : Plane := ![(0, 0), (1, 0), (2, 1), (0, 1), (2, 0)] ⟨s.val, s.val_lt⟩
  AddMonoidHom.mk' (fun y => (t.1*y.1+2*t.2*y.2, t.2*y.1+t.1*y.2)) (by
    intro y z
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)

def dist (v : Plane) := 3 * Q v

lemma sim_dist : ∀ s v, dist (sim s v) = s * dist v := by decide +kernel

lemma dist_zero : ∀ v, dist v = 0 ↔ v = 0 := by decide +kernel
lemma dist_neg : ∀ v, dist (-v) = dist v := by decide +kernel

lemma sim_perm (s : F) (h : s ≠ 0) : Function.Bijective (sim s) := by
  apply Finite.injective_iff_bijective.mp
  intro a b e
  apply sub_eq_zero.mp
  rw [← dist_zero]
  apply (mul_eq_zero.mp (show s * dist (a-b) = 0 by
    rw [← sim_dist, map_sub, e, sub_self, dist_zero])).resolve_left h

def unionBits {ι : Type} (l : List ι) (f : ι → ℕ) : ℕ :=
  l.foldr (fun x a => f x ||| a) 0

private lemma test_union {ι : Type} {l : List ι} {f : ι → ℕ} {x : ι} {k : ℕ}
    (h : x ∈ l) (g : (f x).testBit k) : (unionBits l f).testBit k := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    change (f a ||| unionBits l f).testBit k
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl|h
    · exact .inl g
    exact .inr (ih h)

def bit (a d : Plane) := point a + 25 * point d

def beam (n : ℕ) (z : Plane) : ℕ :=
  unionBits planeList fun d => 2 ^ bit (z - n • d) d

def lit (n mask : ℕ) : ℕ :=
  unionBits planeList fun z => if mask.testBit (point z) then beam n z else 0

def rays (r : F) : ℕ :=
  unionBits planeList fun d => if dist d = r then unionBits planeList fun a => 2 ^ bit a d else 0

def flags (b : F) (n m : ℕ) (i k : Mode) :=
  unionBits (rows b) fun t => lit n (t.mask i) &&& lit m (t.mask k)

/-- Tabulate the masks so that kernel reduction shares each closed entry. -/
def byValue {α : Type} (x : F) (f : F → α) : α :=
  match x.val with
  | 0 => f 0
  | 1 => f 1
  | 2 => f 2
  | 3 => f 3
  | _ => f 4

def byMode (m : Mode) (f : Mode → ℕ) : ℕ :=
  match m.val with
  | 0 => f 0
  | 1 => f 1
  | 2 => f 2
  | 3 => f 3
  | 4 => f 4
  | _ => f 5

@[simp] lemma byValue_apply {α : Type} (x : F) (f : F → α) : byValue x f = f x := by
  fin_cases x <;> rfl

@[simp] lemma byMode_apply (m : Mode) (f : Mode → ℕ) : byMode m f = f m := by
  fin_cases m <;> rfl

def table (b : F) (n m : ℕ) (i k : Mode) :=
  byValue b fun x => byMode i fun u => byMode k fun v => flags x n m u v

def possible (b c r : F) (i j k l : Mode) : Bool :=
  units.any fun t =>
    byValue (t*r) rays &&& table (t*b) 0 3 i k &&& table (t*c) 1 2 j l != 0

/-- A single row in the family for b at site h serves both endpoints. -/
def PairTest (h : Site) (b : F) (i k : Mode) (x z : Plane) : Prop :=
  ∃ t ∈ rows (scale h*b), t.passes i (sim (scale h) x) ∧ t.passes k (sim (scale h) z)

private lemma test_lit (a d : Plane) (n : ℕ) (mask : ℕ)
    (h : mask.testBit (point (a + n • d))) : (lit n mask).testBit (bit a d) := by
  apply test_union (mem_plane (a + n • d))
  rw [ite_eq_left h]
  apply test_union (mem_plane d)
  rw [add_sub_cancel_right, Nat.testBit_two_pow_self]

private lemma PairTest.flags {h : Site} {b : F} {i k : Mode} {x z : Plane}
    (u : PairTest h b i k x z) (a d : Plane) (n m : ℕ)
    (e : x = a + n • d) (f : z = a + m • d) :
    (Four.flags (scale h*b) n m i k).testBit (bit (sim (scale h) a) (sim (scale h) d)) := by
  obtain ⟨t, ht, u, v⟩ := u
  rw [e, map_add, map_nsmul] at u
  rw [f, map_add, map_nsmul] at v
  apply test_union ht
  rw [Nat.testBit_and, Bool.and_eq_true]
  exact ⟨test_lit _ _ _ _ u, test_lit _ _ _ _ v⟩

lemma tested {h : Site} {b c : F} {i j k l : Mode} {x y z w : Plane}
    (q : Line x y z w) (u : PairTest h b i k x z) (v : PairTest h c j l y w) :
    possible b c (dist (y-x)) i j k l := by
  refine List.any_eq_true.mpr ⟨scale h, mem_units _ (scale_ne h), ?_⟩
  let a := sim (scale h) x
  let d := sim (scale h) (y-x)
  have r : (rays (scale h * dist (y-x))).testBit (bit a d) := by
    apply test_union (mem_plane d)
    rw [ite_eq_left (sim_dist _ _)]
    exact test_union (mem_plane a) Nat.testBit_two_pow_self
  have r₁ := u.flags x (y-x) 0 3 (by simp) (by rw [q.2, q.1]; abel)
  have r₂ := v.flags x (y-x) 1 2 (by abel) (by rw [q.1]; abel)
  have z : ((rays (scale h * dist (y-x)) &&& flags (scale h*b) 0 3 i k &&&
      flags (scale h*c) 1 2 j l).testBit (bit a d)) := by
    simp only [Nat.testBit_and, r, r₁, r₂, Bool.and_self, a, d]
  simp only [bne_iff_ne, table, byValue_apply, byMode_apply]
  intro e
  rw [e] at z
  simp at z

lemma unmarked : ∀ b c : F, possible b c (b-c) 0 0 0 0 → b = c := by
  decide +kernel

end Shannon.Four
