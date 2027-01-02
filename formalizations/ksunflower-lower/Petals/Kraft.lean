module

public import Petals.Capacity

/-!
# A Kraft inequality for fractional sunflower codes

We prove the inequality on every restriction to fixed bits, then expand
the price of a one around u/k. The subfamily induction follows the
ManyPetals draft.
-/

@[expose] public section
noncomputable section
namespace Shannon.Petals
open Finset Real

variable {n k : ℕ}

/-- On a subfamily constant off R, the sum of k to the negative number
of ones on R is at most one. -/
theorem fractional_kraft (hk : 1 ≤ k) {A : Finset (Word n)}
    (hc : FractionalCode k A) (R : Finset (Fin n)) (B : Finset (Word n))
    (hB : B ⊆ A) (hfixed : ∀ j ∉ R, ∀ x ∈ B, ∀ y ∈ B, x j = y j) :
    (∑ x ∈ B, ∏ j ∈ R, if x j then (k : ℝ)⁻¹ else 1) ≤ 1 := by
  classical
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  induction R using Finset.strongInductionOn generalizing B with
  | _ R ih =>
    let f (x : Word n) (j : Fin n) := if x j then (k : ℝ)⁻¹ else 1
    let w (x : Word n) := ∏ j ∈ R, f x j
    have hw (x : Word n) : 0 < w x := by
      apply prod_pos
      intro j _
      unfold f
      split <;> positivity
    let M := ∑ x ∈ B, w x
    change M ≤ 1
    by_contra! hM
    have hM0 : 0 < M := by linarith
    let c := (k : ℝ) / M
    have hcp : 0 < c := by unfold c; positivity
    have hsum : (∑ i ∈ B, c * w i) = k := by
      rw [← mul_sum]
      exact div_mul_cancel₀ _ hM0.ne'
    have ht (j : Fin n) (hj : j ∈ R) :
        (∑ x ∈ B, if x j then c * w x else 0) ≤ 1 := by
      let E := B.filter (fun x => x j)
      have hE : E ⊆ B := filter_subset _ _
      have hb := ih (R.erase j) (erase_ssubset hj) E (hE.trans hB) (by
        intro l hl x hx y hy
        by_cases he : l = j
        · subst l
          exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        exact hfixed l (fun h => hl (mem_erase.mpr ⟨he,h⟩)) x (hE hx) y (hE hy))
      rw [← sum_filter]
      calc
        _ = ∑ x ∈ E, M⁻¹ * ∏ i ∈ R.erase j, f x i := by
          apply sum_congr rfl
          intro x hx
          have hx' : x j = true := (mem_filter.mp hx).2
          unfold w
          rw [← mul_prod_erase R (f x) hj, show f x j = (k : ℝ)⁻¹ by simp [f,hx']]
          unfold c
          field_simp
        _ ≤ M⁻¹ * 1 := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left hb (by positivity)
        _ ≤ 1 := by rw [mul_one]; exact inv_le_one_of_one_le₀ hM.le
    have he : ∀ i ∈ B, ∀ l ∈ B, i = l := by
      apply hc B (fun i => i) (fun i => c * w i) (fun _ hi => hB hi)
        (fun i _ => mul_pos hcp (hw i)) hsum
      intro j
      by_cases hj : j ∈ R
      · exact .inr (ht j hj)
      by_cases hf : ∀ i ∈ B, i j = true
      · exact .inl hf
      push Not at hf
      obtain ⟨a, ha, hfa⟩ := hf
      right
      rw [sum_eq_zero (fun i hi => by simp [hfixed j hj i hi a ha, hfa])]
      exact zero_le_one
    have hwu (x : Word n) : w x ≤ 1 := by
      apply prod_le_one₀
      · intro j _
        unfold f
        split <;> positivity
      intro j _
      unfold f
      split
      · exact inv_le_one_of_one_le₀ (by linarith)
      exact le_rfl
    have hs : B.card ≤ 1 := Finset.card_le_one.mpr he
    have hc' : (B.card : ℝ) ≤ 1 := by exact_mod_cast hs
    exact hM.not_ge ((sum_le_sum (s := B) (fun x _ => hwu x)).trans
      (by simpa using hc'))

theorem weight_bound (hk : 1 ≤ k) {A : Finset (Word n)} (hc : FractionalCode k A)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    binaryWeight u v A ≤ max u (u + v - u/k) ^ n := by
  classical
  let d := max 0 (v - u/k)
  let f (b : Bool) := if b then (k : ℝ)⁻¹ else 1
  have hd : 0 ≤ d := le_max_left _ _
  have hbit (b : Bool) : (if b then v else u) ≤ u * f b + if b then d else 0 := by
    cases b
    · simp [f]
    · simp [f, ← div_eq_mul_inv]
      linarith [show v - u/k ≤ d from le_max_right _ _]
  have he : max u (u + v - u/k) ^ n = ∏ _ : Fin n, (u+d) := by
    rw [prod_const, card_univ, Fintype.card_fin, show u+d = max u (u+v-u/k) by
      rw [show d = _ from rfl, add_max, add_zero, ← add_sub_assoc]]
  rw [binaryWeight, he]
  refine le_trans (b := ∑ w ∈ A, ∏ j, (u * f (w j) + if w j then d else 0)) ?_ ?_
  · apply sum_le_sum
    exact fun w _ => prod_le_prod₀ (by intros; split <;> assumption) (fun j _ => hbit _)
  simp only [prod_add]
  rw [sum_comm]
  apply sum_le_sum
  intro R _
  simp only [prod_ite_zero, mul_ite, mul_zero, ← sum_filter, ← sum_mul, prod_mul_distrib, ← mul_sum]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => hd)
  apply mul_le_of_le_one_right (prod_nonneg fun _ _ => hu)
  apply fractional_kraft hk hc R _ (filter_subset _ _)
  intro j hj x hx y hy
  have hmem : j ∈ univ \ R := mem_sdiff.mpr ⟨mem_univ _,hj⟩
  exact ((mem_filter.mp hx).2 j hmem).trans ((mem_filter.mp hy).2 j hmem).symm

theorem frac_upper (hk : 1 ≤ k) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    fracSF k u v ≤ max u (u + v - u/k) := by
  apply csSup_le
  · exact ⟨_, 1, by decide, _, frac_singleton k (fun _ => true), rfl⟩
  rintro _ ⟨n, hn, A, hc, rfl⟩
  have hb : 0 ≤ binaryWeight u v A := by
    exact sum_nonneg fun _ _ => prod_nonneg (by intros; split <;> assumption)
  exact (rpow_le_rpow hb (weight_bound hk hc hu hv) (by positivity)).trans_eq
    (pow_rpow_inv_natCast (hu.trans (le_max_left _ _)) hn.ne')

end Shannon.Petals
