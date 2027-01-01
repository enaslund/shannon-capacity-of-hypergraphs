module

public import CompleteGraph.Return

@[expose] public section

/-!
# The ten triples on six points

The empty support is the doubled letter, and the ten triples are the
independent singleton group. Their weights give a cubic change of input.
-/

noncomputable section
namespace Shannon.Complete
open Tensor Signed Target
open scoped NNReal

namespace Design

def tripleWord : Fin 10 → Fin 6 → Fin 2 :=
  ![![1,1,0,1,0,0], ![1,1,0,0,0,1], ![1,0,1,1,0,0], ![1,0,1,0,1,0],
    ![1,0,0,0,1,1], ![0,1,1,0,1,0], ![0,1,1,0,0,1], ![0,1,0,1,1,0],
    ![0,0,1,1,0,1], ![0,0,0,1,1,1]]

def word : Unit ⊕ Fin 10 → Fin 6 → Fin 2
  | .inl _ => fun _ => 0
  | .inr i => tripleWord i

variable (x : ℝ) (hx : 0 < x)

def triples (hx : 0 < x) : Graph :=
  free 10 (fun _ => (x^3).toNNReal) ⟨0,Real.toNNReal_pos.mpr (pow_pos hx _)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def reading (hx : 0 < x) :
    Weighted.Reading (pair true (Binary.atom (x^6) (pow_pos hx _)) (triples x hx)).val
      (power (Binary.sun x) 6).val where
  word := word
  projects := by
    change ∀ i j k : Unit ⊕ Fin 10, (∀ a, S2 (word i a) (word j a) (word k a)) → _
    rintro (i|i) (j|j) (k|k) <;>
      simp only [pair,triples,free,Weighted.pair,Binary.atom,Weighted.atom] <;>
      try trivial
    all_goals revert i j k; unfold S2; decide +kernel
  weights := by
    change ∀ i : Unit ⊕ Fin 10, (∏ j, (Binary.sun x).val.mass (word i j)) = _
    rintro (_|i)
    · change (∏ _ : Fin 6, x.toNNReal) = (x^6).toNNReal
      simp [Real.toNNReal_pow hx.le]
    · change (∏ j, (Binary.sun x).val.mass (tripleWord i j)) = (x^3).toNNReal
      fin_cases i <;> simp [Fin.prod_univ_succ, tripleWord, Binary.sun, Weighted.sun,
        Real.toNNReal_pow hx.le] <;> ring

variable {T : Graph} (V : Global T)
include hx in
theorem value : S V (x^6) (10*x^3) ≤ S V x 1 ^ 6 := by
  rw [s_eq]
  refine le_trans ?_ ((V.transport _ _ (reading x hx)).trans
    (power_le V (Binary.sun x) 6))
  apply s_pair V (by positivity) (by positivity) (Binary.atom_price V _ _).ge
  unfold triples
  rw [free_price]
  simp [max_eq_left (pow_pos hx 3).le]

end Design

/-- The power inequality includes the change of scale. -/
theorem six_step {x : ℝ} (hx : 0 < x) : 10*x^3 * F (x^3/10) ≤ F x ^ 6 := by
  let V := (global_exists (Binary.sun x)).some
  rw [F_exact x]
  have h := Design.value x hx V
  rw [S_scale V _ _ (pow_pos hx 6).le (by positivity),
    show x^6/(10*x^3) = x^3/10 by field_simp] at h
  exact (mul_le_mul_of_nonneg_left (F_le V _) (by positivity)).trans h

theorem k_step {n : ℕ} [NeZero n] {x : ℝ} (hx : 0 < x) (h : x ≤ k n) :
    10*x^3 * F (x^3/10) ≤ k (n+1) ^ 6 :=
  (six_step hx).trans (pow_le_pow_left₀ (hx.le.trans (le_F x))
    ((F_mono (k_pos n).le h).trans (F_step n)) _)

end Shannon.Complete
