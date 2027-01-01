module

public import CompleteGraph.Ordered
public import CompleteGraph.Design

@[expose] public section

/-!
# Finite alphabets from a uniform family

The recurrence keeps a (1 - r/d) fraction of the previous log rate.
Iterating it gives the exponent of the block construction directly.
The ten-triple substitution also rules out a least fixed point below √10.
-/

noncomputable section
namespace Shannon.Complete
open Real

theorem family_bound_ordered {d r n : ℕ} {ι : Type} [Fintype ι]
    {A : ι → Set (Fin d)} (hA : SunflowerFree A) (hu : ∀ i, (A i).ncard = r)
    (hr : 0 < r) (hn : 0 < n) :
    (Fintype.card ι : ℝ) ^ ((1-(1-(r:ℝ)/d)^(n-1))/(r:ℝ)) ≤ o n := by
  have : NeZero n := ⟨hn.ne'⟩
  rcases isEmpty_or_nonempty ι with he|hi
  · rw [Fintype.card_eq_zero,Nat.cast_zero]
    refine le_trans ?_ (one_le_o _)
    by_cases h : (1-(1-(r:ℝ)/d)^(n-1))/(r:ℝ) = 0
    · rw [h, rpow_zero]
    · exact (zero_rpow h).le.trans zero_le_one
  obtain ⟨i⟩ := hi
  have hrd : r ≤ d := by simpa [hu] using (A i).ncard_le_card
  have hd := hr.trans_le hrd
  have cm : 0 < (Fintype.card ι : ℝ) := by
    have : Nonempty ι := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  have rr : 0 < (r:ℝ) := by exact_mod_cast hr
  have dd : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [← log_le_log_iff (rpow_pos_of_pos cm _) (o_pos n),log_rpow cm]
  clear this
  induction n, hn using Nat.le_induction with
  | base => simp [o_one]
  | succ n hn ih =>
    have : NeZero n := ⟨by omega⟩
    have h := log_le_log (mul_pos cm (pow_pos (o_pos n) _)) ((uniform_weight hA hu hd (o_pos n).le).trans
      (pow_le_pow_left₀ (zero_le_one.trans (one_le_F _)) (ordered_step n) d))
    rw [log_mul cm.ne' (pow_pos (o_pos n) _).ne', log_pow, log_pow, Nat.cast_sub hrd] at h
    have ht := mul_le_mul_of_nonneg_left ih
      (sub_nonneg.mpr (by exact_mod_cast hrd : (r:ℝ) ≤ d))
    rw [Nat.add_sub_cancel]
    have e : ((1-(1-(r:ℝ)/d)^n)/(r:ℝ))*log (Fintype.card ι) * d =
        log (Fintype.card ι) +
          ((d:ℝ)-r)*(((1-(1-(r:ℝ)/d)^(n-1))/(r:ℝ))*log (Fintype.card ι)) := by
      rw [show (1-(r:ℝ)/d)^n = (1-(r:ℝ)/d)^(n-1) * (1-(r:ℝ)/d) by
        rw [← pow_succ,Nat.sub_add_cancel hn]]
      field_simp
      ring
    exact le_of_mul_le_mul_right (e.le.trans (by linarith only [h,ht])) dd

theorem family_bound {d r n : ℕ} {ι : Type} [Fintype ι]
    {A : ι → Set (Fin d)} (hA : SunflowerFree A) (hu : ∀ i, (A i).ncard = r)
    (hr : 0 < r) (hn : 0 < n) :
    (Fintype.card ι : ℝ) ^ ((1-(1-(r:ℝ)/d)^(n-1))/(r:ℝ)) ≤ k n := by
  have : NeZero n := ⟨hn.ne'⟩
  exact (family_bound_ordered hA hu hr hn).trans (o_le_k n)

theorem fixed_cube {b : ℝ} (hb : F b = b) : F (b^3/10) = b^3/10 := by
  have h := zero_lt_one.trans_le ((one_le_F b).trans_eq hb)
  apply le_antisymm _ (le_F _)
  have s := six_step h
  rw [hb] at s
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 10*b^3)
  exact s.trans_eq (by ring)

/-- A finite least fixed point satisfies b ≤ b³/10. -/
theorem sqrt_ten_le_c₃ : (↑(√10) : EReal) ≤ c₃ := by
  generalize he : c₃ = c
  induction c using EReal.rec with
  | bot => exact ((EReal.bot_lt_coe _).not_ge (one_le_c₃.trans_eq he)).elim
  | top => exact le_top
  | coe b =>
    have e := least_fixed he
    have h : 0 < b := zero_lt_one.trans_le (EReal.coe_le_coe_iff.mp (one_le_c₃.trans_eq he))
    have a : b ≤ b^3/10 := e.2 (fixed_cube e.1)
    apply EReal.coe_le_coe
    apply (sqrt_le_iff.mpr ⟨h.le,?_⟩)
    apply le_of_mul_le_mul_right _ h
    linarith only [a]

end Shannon.Complete
