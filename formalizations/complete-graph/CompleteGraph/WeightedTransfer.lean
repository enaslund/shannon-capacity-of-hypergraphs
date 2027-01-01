module

public import CompleteGraph.Alphabet
public import CompleteGraph.Transfer

@[expose] public section

/-! # The three-slot inequality at arbitrary nonnegative weights -/

noncomputable section
namespace Shannon.Complete.Trial
open Real

variable {Ω Q₁ Q₂ Q₃ R : Type} [Fintype Ω] [Fintype Q₁] [Fintype Q₂] [Fintype Q₃]
  [Field R] {n : ℕ} {p : Ω → ℝ}
  (A : Slot R n p Q₁) (B : Slot R n p Q₂) (C : Slot R n p Q₃)

theorem weighted_transfer (μ : Fin n → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hp : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    {t m a b c : ℝ} (ht : 0 < t) (hm : 0 < m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hc' : a+b+c ≤ 3)
    (hA : A.cost ≤ a) (hB : B.cost ≤ b) (hC : C.cost ≤ c)
    (hM : moment A B C ≤ m) (hT : LocalTests A B C (fun i => t*μ i^3) 1 1) :
    kWeighted μ ^ 3 ≤ m/t := by
  let s := (m/t)^((3:ℝ)⁻¹)
  have hs : 0 < s := rpow_pos_of_pos (div_pos hm ht) _
  have he : s^3 = m/t := by
    simpa [s] using rpow_inv_natCast_pow (div_pos hm ht).le (by decide : (3:ℕ) ≠ 0)
  have ht' : s^3*t = m := by rw [he,div_mul_cancel₀ _ ht.ne']
  have h : kWeighted μ ≤ s := by
    refine weighted_le_of_bound hμ hs fun _ _ _ _ w hw =>
      weighted_finite A B C w μ hp hp1 hw hμ zero_lt_one zero_lt_one (by norm_num)
        ht hm hs ht' ha hb hc ?_ hA hB hC ?_ hT
    · simpa only [rpow_one] using prod_le_one ha hb hc hc'
    · simpa only [skewMoment,moment,rpow_one] using hM
  exact (pow_le_pow_left₀ (weighted_nn μ) h 3).trans_eq he

end Shannon.Complete.Trial
