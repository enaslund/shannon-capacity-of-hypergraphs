module

public import Shannon.Fixed.Affine

@[expose] public section

/-! # Delete one endpoint of every progression with an odd step -/

namespace Shannon.Dyad.Affine
open Finset
open scoped BigOperators Classical
noncomputable section

variable {q n r : ℕ} [NeZero q] (A : Finset (Space q n))

def clean (T : Test q n r) := univ.filter fun x => applyAt T x ∈ A ∧
  ∀ y, applyAt T y ∈ A → applyAt T (y+y-x) ∈ A → Even (x-y)

lemma safe_clean (T : Test q n r) : Safe (clean A T) := by
  intro x hx y hy z hz he
  have e : y+y-x = z := by rw [← he,add_sub_cancel_left]
  exact (mem_filter.mp hx).2.2 y (mem_filter.mp hy).2.1 (e.symm ▸ (mem_filter.mp hz).2.1)

def bad (T : Test q n r) (x y : Space q r) :=
  if Even (x-y) then 0 else success A (applyAt T x) (applyAt T y)

omit [NeZero q] in
lemma bad_nonneg (T : Test q n r) (x y : Space q r) : 0 ≤ bad A T x y := by
  unfold bad success
  split_ifs <;> norm_num

lemma delete (T : Test q n r) (x : Space q r) :
    check A (applyAt T x) ≤ check (clean A T) x + ∑ y, bad A T x y := by
  have hs := sum_nonneg (s := univ) fun y _ => bad_nonneg A T x y
  by_cases h : x ∈ clean A T
  · simp [check,h]; split <;> linarith
  rw [check,check,ite_eq_right h,zero_add]
  split
  · rename_i hx
    simp only [clean,mem_filter,mem_univ,true_and,hx] at h
    push Not at h
    obtain ⟨y,hy,hz,he⟩ := h
    rw [ap] at hz
    refine le_trans ?_ (single_le_sum (fun y _ => bad_nonneg A T x y) (mem_univ y))
    simp [bad,success,he,hx,hy,hz]
  exact hs

lemma expected_bad (hq : ∃ h : ℕ, q = 2^h) (x y : Space q r) :
    (𝔼 T, bad A T x y) ≤ frequency A := by
  unfold bad
  by_cases h : Even (x-y)
  · simpa only [h,ite_true,expect_const_zero] using
      (frequency_nonneg A : 0 ≤ frequency A)
  simp only [h,ite_false]
  exact le_of_eq (uniform _ (fun T U => Prod.ext (add x T U) (add y T U))
    (pair hq h) (fun w => success A w.1 w.2))

/-- A progression frequency lower bound in any set denser than
the best even-step set in dimension r, with the dependence on r explicit. -/
theorem density_le (hq : ∃ h : ℕ, q = 2^h) {a : ℝ}
    (ind : ∀ S : Finset (Space q r), Safe S → density S ≤ a) :
    density A ≤ a + (q:ℝ)^r * frequency A := by
  have hu (x : Space q r) : (𝔼 T, check A (applyAt T x)) = density A :=
    uniform _ (add x) (single x) (check A)
  have hs (x : Space q r) : (𝔼 T, ∑ y, bad A T x y) ≤ (q:ℝ)^r * frequency A := by
    rw [expect_sum_comm]
    simpa only [sum_const,card_univ,card_space,nsmul_eq_mul,Nat.cast_pow] using
      sum_le_sum (s := univ) (fun y _ => expected_bad A hq x y)
  have h := expect_le_expect (s := univ) fun (x : Space q r) _ =>
    expect_le_expect (s := univ) fun T _ => delete A T x
  simp only [hu,Fintype.expect_const,expect_add_distrib] at h
  rw [expect_comm] at h
  exact h.trans (add_le_add (expect_le univ_nonempty fun T _ => ind _ (safe_clean A T))
    (expect_le univ_nonempty fun x _ => hs x))

end
end Shannon.Dyad.Affine
