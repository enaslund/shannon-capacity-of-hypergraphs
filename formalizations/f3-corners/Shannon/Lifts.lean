module

public import Shannon.Quadrature

@[expose] public section

/-!
# The residual problem after a circle label

For one position the remaining symbols are three trits summing to zero.
The observer on axis j knows just the j-th trit. Its input weight is a
fourth power because the mass assigned to a first digit is a sixth power.
-/

namespace Shannon.TernaryCorner
open Finset
noncomputable section

abbrev Triple := {r : J → Trit // r 0 + r 1 + r 2 = 0}
abbrev Law := J → Trit → ℝ

abbrev liftGame (f : Law) : Game where
  X := Triple
  same x y j := x.val j = y.val j
  weight x := (∏ j, f j (x.val j))^4
  nn x := by exact Even.pow_nonneg (by decide : Even 4) _

abbrev turn (e : Equiv.Perm J) (g : Game) : Game where
  X := g.X
  same x y j := g.same x y (e j)
  weight := g.weight
  nn := g.nn

theorem Earns.turn_axes {n : ℕ} {g : Game} {r : ℝ} (h : Earns n g r) (e : Equiv.Perm J) :
    Earns n (turn e g) r := by
  obtain ⟨p,hp⟩ := h
  let q : Program n (turn e g) := {
    E := p.E
    input := p.input
    lab t i j := p.lab t i (e j)
    zero t i := by
      rw [← Fin.sum_univ_three (fun j => p.lab t i (e j)), Equiv.sum_comp e (p.lab t i),
        Fin.sum_univ_three,p.zero]
    cost t i j := p.cost t i (e j)
    nn _ _ _ := p.nn _ _ _
    determine := fun i l w => p.determine _ _ (fun t =>
      funext (e.surjective.forall.mpr (fun j => congrFun (w t) j)))
    cover := fun t i j => by
      obtain ⟨a,u⟩ := p.cover t i (e j)
      exact ⟨a,fun l r w => u l r (fun k hk =>
        funext (e.surjective.forall.mpr (fun j => congrFun (w k hk) j)))⟩ }
  refine ⟨q,hp.trans_eq (sum_congr rfl fun i _ => ?_)⟩
  simp only [Program.reward,q, Equiv.prod_comp e]

theorem Priced.turn_axes {n : ℕ} {g : J → Game} {r : ℝ}
    (h : Priced n g r) (e : Equiv.Perm J) :
    Priced n (fun j => turn e (g j)) r := by
  obtain ⟨a,t⟩ := h
  exact ⟨{a with
    solo := fun j => (a.solo j).turn_axes e
    joint := a.joint.turn_axes e },t⟩

abbrev Density := Trit → ℝ → ℝ

/-- Reflection about the midpoint of the unit interval swaps the
two outer thirds of the circle. -/
def Reflects (f : Density) := ∀ (r : Trit) (x : ℝ), f r (-x) = f (-1-r) x

def expense (f : Density) (p : Point) := ∑ r, f r p.1 ^ 6

namespace Tiles

/-- Duffy coordinates on a triangle, both parameters in [-1,1]. -/
def shape (p : Point) : J → ℝ :=
  ![(1-p.1)/2, (1+p.1)*(1-p.2)/4, (1+p.1)*(1+p.2)/4]

def phase (u : Patch) (j : J) (p : Point) :=
  dot (fun i => (vert u i j : ℝ)) (shape p) / 18

def arg (u : Patch) (j : J) (p : Point) :=
  (if negative u j then -2 else 2) * phase u j p - 1

def law (f : Density) (u : Patch) (p : Point) : Law :=
  fun j r => f (if negative u j then -r else r) (arg u j p)

def group (f : Density) (k : J) (p : Point) (i : J) :=
  liftGame (law f (k,i) p)

variable {N : ℕ}

private theorem bary_eq (x : Grid N) (i) :
    shape (Mesh.point x) i = (bary x i : ℝ)/N := by
  have a : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt x.1.isLt
  have b : (0:ℝ) < x.1.val + 1 := by positivity
  fin_cases i <;> simp [shape,bary,Mesh.point,Mesh.endpt,Mesh.node] <;> field_simp <;> ring

/-- Signed coordinate, expressed as a fraction of the grid size. -/
def signed (t : Tile) (x : Grid N) (j : J) : ℝ :=
  ((dot (axis t j) (bary x) : ℤ) : ℝ) / (18*N)

theorem signed_eq (t : Tile) (x : Grid N) (j : J) :
    signed t x j = if t.2.1 then -phase t.1 (spin t.2 j) (Mesh.point x)
      else phase t.1 (spin t.2 j) (Mesh.point x) := by
  simp only [signed,phase,dot,axis,bary_eq,Int.cast_add,Int.cast_mul]
  cases h : t.2.1 <;> simp [sign,h] <;> ring

/-- Center the fractional part in [-1,1]. -/
def centered (t : Tile) (x : Grid N) (j : J) : ℝ :=
  2 * (signed t x j + if isNeg t j then 1 else 0) - 1

theorem oriented (t : Tile) (x : Grid N) (j) :
    centered t x j = if isNeg t j then -arg t.1 (spin t.2 j) (Mesh.point x)
      else arg t.1 (spin t.2 j) (Mesh.point x) := by
  rw [centered,signed_eq,arg,isNeg]
  cases t.2.1 <;> cases negative t.1 (spin t.2 j) <;> norm_num <;> ring

private theorem span (t : Tile) (x : Grid N) (j : J) :
    if isNeg t j then -12 * (N:ℤ) ≤ dot (axis t j) (bary x) ∧ dot (axis t j) (bary x) ≤ 0
    else 0 ≤ dot (axis t j) (bary x) ∧ dot (axis t j) (bary x) ≤ 12 * (N:ℤ) := by
  have v (i : J) : -12 * bary x i ≤ axis t j i * bary x i ∧
      axis t j i * bary x i ≤ 12 * bary x i :=
    ⟨mul_le_mul_of_nonneg_right (small _ _ _).1 (bary_nn x i),
     mul_le_mul_of_nonneg_right (small _ _ _).2 (bary_nn x i)⟩
  have z := signs t j
  have w := bary_sum x
  unfold dot
  split at z
  · rw [ite_eq_left ‹_›]
    have e (i : J) : axis t j i ≤ 0 := by
      fin_cases i <;> simp [top] at * <;> omega
    have l (i : J) := mul_nonpos_of_nonpos_of_nonneg (e i) (bary_nn x i)
    constructor <;> linarith [l 0,l 1,l 2,v 0,v 1,v 2]
  · rw [ite_eq_right ‹_›]
    have e (i : J) : 0 ≤ axis t j i := by
      fin_cases i <;> simp [bot] at * <;> omega
    have l (i : J) := mul_nonneg (e i) (bary_nn x i)
    constructor <;> linarith [l 0,l 1,l 2,v 0,v 1,v 2]

theorem centered_unit (t : Tile) (x : Grid N) (j) : |centered t x j| ≤ 1 := by
  have hp : (0:ℝ) < N := by
    have h : 0 < N := Nat.zero_lt_of_lt x.1.isLt
    positivity
  have h := span t x j
  unfold centered signed
  split at h
  · rw [ite_eq_left ‹_›,abs_le]
    have u : (-12:ℝ)*N ≤ ((dot (axis t j) (bary x) : ℤ) : ℝ) := by exact_mod_cast h.1
    have v : ((dot (axis t j) (bary x) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h.2
    constructor <;> field_simp <;> linarith
  · rw [ite_eq_right ‹_›,abs_le]
    have u : (0:ℝ) ≤ ((dot (axis t j) (bary x) : ℤ) : ℝ) := by exact_mod_cast h.1
    have v : ((dot (axis t j) (bary x) : ℤ) : ℝ) ≤ 12*N := by exact_mod_cast h.2
    constructor <;> field_simp <;> linarith

/-- The unshifted portion of the cyclic digit. -/
def smallDigit (t : Tile) (x : Grid N) (c : Fin 6) (j : J) : ℕ :=
  (position t x c j + if isNeg t j then (size N : ℤ) else 0).toNat

theorem smallDigit_spec (t) (x : Grid N) (c j) :
    (smallDigit t x c j : ℤ) = position t x c j + (if isNeg t j then (size N : ℤ) else 0) ∧
      4 ≤ smallDigit t x c j ∧ smallDigit t x c j < size N := by
  have l := position_range t x c j
  unfold smallDigit
  cases h : isNeg t j <;> simp [h] at l ⊢ <;> omega

private theorem offset_bound (t : Tile) (x : Grid N) (c j) :
    |position t x c j - dot (axis t j) (bary x)| ≤ 144 := by
  have e (i : J) : |axis t j i * offset t.1 c i| ≤ 12 * offset t.1 c i := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ offset t.1 c i by have := offpos t.1 c i; omega)]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr (small _ _ _)) (by have := offpos t.1 c i; omega)
  have u : |dot (axis t j) (offset t.1 c)| ≤ 12*72 := by
    unfold dot
    apply (abs_add_le _ _).trans
    apply (add_le_add ((abs_add_le _ _).trans (add_le_add (e 0) (e 1))) (e 2)).trans
    rw [← mul_add, ← mul_add,offsum]
  unfold position
  rw [add_sub_cancel_left,abs_le]
  rw [abs_le] at u
  omega

/-- The grid displacement, the carry and the use of right endpoints
together move the argument by at most 40/N. -/
theorem close (t : Tile) (x : Grid N) (c j) (d : ℕ) (hd : d ≤ 2) :
    |Mesh.node (size N) (smallDigit t x c j - d + 1) - centered t x j| ≤ 40 / (N:ℝ) := by
  let z := dot (axis t j) (bary x)
  let r := smallDigit t x c j - d + 1
  let w : ℤ := if isNeg t j then 1 else 0
  have hs := smallDigit_spec t x c j
  have b : -12 * (N : ℤ) ≤ z ∧ z ≤ 12 * (N : ℤ) := by
    have e := span t x j
    unfold z
    split at e <;> omega
  have e : |(r:ℤ) - (z + w * size N)| ≤ 145 := by
    have u := abs_le.mp (offset_bound t x c j)
    rw [abs_le]
    unfold r w z
    by_cases i : isNeg t j <;> simp [i] at hs ⊢ <;> omega
  have u : |(r:ℝ) - ((z:ℝ) + (w:ℝ) * size N)| ≤ 145 := by exact_mod_cast e
  have l : -12 * (N:ℝ) ≤ (z:ℝ) := by exact_mod_cast b.1
  have v : (z:ℝ) ≤ 12 * (N:ℝ) := by exact_mod_cast b.2
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt x.1.isLt
  have h : (if isNeg t j then (1:ℝ) else 0) = (w:ℝ) := by simp [w]
  rw [Mesh.node,centered,signed,h,abs_le]
  change - (40 / (N:ℝ)) ≤ 2*r / (size N:ℝ) - 1 - (2*((z:ℝ)/(18*N) + (w:ℝ))-1) ∧
    2*r / (size N:ℝ) - 1 - (2*((z:ℝ)/(18*N) + (w:ℝ))-1) ≤ 40 / (N:ℝ)
  simp only [size,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at u ⊢
  rw [abs_le] at u
  constructor <;> field_simp <;>
    linarith [mul_le_mul_of_nonneg_right u.1 hn.le, mul_le_mul_of_nonneg_right u.2 hn.le]

end Tiles
end
end Shannon.TernaryCorner
