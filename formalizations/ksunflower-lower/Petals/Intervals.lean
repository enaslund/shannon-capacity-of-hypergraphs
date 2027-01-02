module

public import Petals.Capacity

/-! # Counting by interval overlap -/

@[expose] public section
noncomputable section
namespace Shannon.Petals
open Finset

/-- Split at the largest left endpoint. All intervals extending to the
right of the cut contain the smallest of their right endpoints. -/
lemma length_sum_le {ι : Type} (s : Finset ι) {lo hi : ι → ℝ} {L U C : ℝ}
    (hLU : L ≤ U) (hC : 0 ≤ C)
    (hb : ∀ i ∈ s, L ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ U)
    (h : ∀ y : ℝ, ((s.filter fun i => y ∈ Set.Ioc (lo i) (hi i)).card : ℝ) ≤ C) :
    (∑ i ∈ s, (hi i - lo i)) ≤ C * (U-L) := by
  classical
  induction s using Finset.strongInductionOn generalizing U hi with
  | _ s ih =>
    obtain hs | hs := s.eq_empty_or_nonempty
    · subst s
      rw [sum_empty]
      exact mul_nonneg hC (sub_nonneg.mpr hLU)
    obtain ⟨a,ha,hmax⟩ := s.exists_max_image lo hs
    let t := s.filter fun i => lo a < hi i
    have ht : (t.card : ℝ) ≤ C := by
      obtain e | e := t.eq_empty_or_nonempty
      · simpa [e] using hC
      obtain ⟨b,hb',hmin⟩ := t.exists_min_image hi e
      apply le_trans _ (h (hi b))
      apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi'
      obtain ⟨his,_⟩ := mem_filter.mp hi'
      exact mem_filter.mpr ⟨his, (hmax i his).trans_lt (mem_filter.mp hb').2, hmin i hi'⟩
    have h' : (∑ i ∈ s, (min (hi i) (lo a) - lo i)) ≤ C*(lo a - L) := by
      rw [← sum_erase_add _ _ ha, min_eq_right (hb a ha).2.1, sub_self, add_zero]
      apply ih _ (erase_ssubset ha) (hb a ha).1
      · intro i hi'
        have his := (mem_erase.mp hi').2
        exact ⟨(hb i his).1,le_min (hb i his).2.1 (hmax i his),min_le_right _ _⟩
      · intro y
        apply le_trans _ (h y)
        apply Nat.cast_le.mpr
        apply card_le_card
        intro i hi'
        obtain ⟨his,hl,hr⟩ := mem_filter.mp hi'
        exact mem_filter.mpr ⟨(mem_erase.mp his).2,hl,hr.trans (min_le_left _ _)⟩
    have hU := (hb a ha).2.1.trans (hb a ha).2.2
    calc
      _ ≤ ∑ i ∈ s, ((min (hi i) (lo a) - lo i) + if lo a < hi i then U-lo a else 0) := by
        apply sum_le_sum
        intro i hi'
        split
        · next h₁ => rw [min_eq_right h₁.le]; linarith [(hb i hi').2.2]
        · next h₁ => rw [min_eq_left (le_of_not_gt h₁), add_zero]
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
        linarith only [h', mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hU)]

end Shannon.Petals
