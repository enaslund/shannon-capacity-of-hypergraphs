module

public import Shannon.SeedBound

@[expose] public section

/-!
# Splitting the seven-position product at the empty zero set

Words are listed as masks of ones. Keep the 49 nonempty zero sets
of the original construction in one arm. Put a second disjoint
family of 49 words in the other arm. A weak triple through the central
word 127 must have its other words equal. The same check also verifies
all the signed, ordered and disjoint splits inside the two arms.
-/

namespace Shannon.Axial.Residual
open Schedule Tensor Target

def masks : Fin 18 → List ℕ :=
  ![[63,95,111,119,123,125,126],[5,9,10,18,20],[32],[39,46,51,57,60,101,105,106,114,116],
    [3,6,12,17,24],[64],[75,77,85,86,90,99,102,108,113,120],[127],[71,78,83,89,92],
    [43,45,53,54,58],[124,122,118,110,94,62],[0],[112,104,82,76,70,52,42,38,28,26],
    [100,98,88,84,74,56,50,44,22,14],[81,67,41,37,29,27,23,15],
    [121,117,107,103,93,79,59,55],[115,109,87,47],[91,61]]

def leaf (i : Fin 18) := Seeds.row [] (masks i)

def primary := triple (leaf 0)
  (merge true (leaf 1) (merge false (leaf 8) (merge true (leaf 2) (leaf 3))))
  (merge true (leaf 4) (merge false (leaf 9) (merge true (leaf 5) (leaf 6))))

def secondary := merge true (triple (leaf 10) (merge true (leaf 11) (leaf 12)) (leaf 13))
  (merge true (merge true (merge true (leaf 14) (leaf 15)) (leaf 16)) (leaf 17))

set_option maxHeartbeats 18000000 in
private theorem check_primary : Seeds.Projects 7 primary :=
  Seeds.check_sound (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 18000000 in
private theorem check_secondary : Seeds.Projects 7 secondary :=
  Seeds.check_sound (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem checked : Seeds.Projects 7 (triple (leaf 7) secondary primary) :=
  project_triple (by decide +kernel) (Seeds.check_sound (by decide +kernel) (by decide +kernel))
    check_secondary check_primary

noncomputable section

def ratios (a t s : ℝ) (i : ℕ) := if i < 5 then a else if i = 5 then t else s

def masses (a t s : ℝ) : Fin 18 → ℝ :=
  let y := a*(t+s)
  let m := 2*a^4+3*a^3*(t+s)+2*a^2*(t*s)
  let z := 2*a^2+y
  ![5*a+t+s, 5*a^3*t*s, a^5*s, 5*a^2*s+5*a^3,
    5*a^3*s*t, a^5*t, 5*a^2*t+5*a^3, 1, 5*a^2*t, 5*a^2*s,
    4*a^2+y, a^5*(t*s), m, m, 2*a^3*(t+s)+4*a*(t*s), 2*z, z, y]

set_option maxHeartbeats 6000000 in
private theorem mass (a t s : ℝ) (i : Fin 18) :
    rowMass (ratios a t s) (masks i) = masses a t s i := by
  fin_cases i <;>
    norm_num [masses,rowMass,masks,Schedule.weight,Finset.prod_range_succ,ratios,Nat.testBit,
      -mul_eq_mul_right_iff,-mul_eq_mul_left_iff] <;> ring

variable {T : Graph} (V : Global T)

def side (a t s : ℝ) :=
  S V (5*a^3*t*s) (5*a^2*t+S V (a^5*s) (5*a^2*s+5*a^3))

def main (a t s : ℝ) := A V (5*a+t+s) (side V a t s) (side V a s t)

def spare (a t s : ℝ) :=
  let y := a*(t+s)
  let m := 2*a^4+3*a^3*(t+s)+2*a^2*(t*s)
  let z := 2*a^2+y
  S V (A V (4*a^2+y) (S V (a^5*(t*s)) m) m)
    (S V (S V (S V (2*a^3*(t+s)+4*a*(t*s)) (2*z)) z) y)

theorem bound {a t s : ℝ} (ha : 0 < a) (ht : 0 < t) (hs : 0 < s) :
    A V 1 (spare V a t s) (main V a t s) ≤ Binary.s V a ^ 5 * Binary.s V t * Binary.s V s := by
  have hv (i) : 0 < ratios a t s i := by unfold ratios; split_ifs <;> assumption
  have valid : ∀ i, masks i ≠ [] ∧ (masks i).Nodup := by decide +kernel
  have p (i : Fin 18) : priced V (cubeWeight 7 (ratios a t s)) (leaf i) (masses a t s i) := by
    rw [← mass,rowMass,weight_eq]
    exact price_row V _ (cube_pos _ _ hv) (valid i).1 (valid i).2
  have h := (p 0).triple ((p 1).ordered ((p 8).add ((p 2).ordered (p 3))))
    ((p 4).ordered ((p 9).add ((p 5).ordered (p 6))))
  have r := ((p 10).triple ((p 11).ordered (p 12)) (p 13)).ordered
    ((((p 14).ordered (p 15)).ordered (p 16)).ordered (p 17))
  have e : (∏ i ∈ Finset.range 7, Binary.s V (ratios a t s i)) =
      Binary.s V a ^ 5 * Binary.s V t * Binary.s V s := by
    norm_num [Finset.prod_range_succ,ratios,-mul_eq_mul_right_iff,-mul_eq_mul_left_iff]
    ring
  rw [← e]
  exact ((p 7).triple r h).cube hv checked

end
end Shannon.Axial.Residual
