module

public import Shannon.Pooled.Bound
public import Shannon.PriceLines

@[expose] public section

/-! # The two-letter test at width .180 -/

namespace Shannon.Probe
noncomputable section
open Set MeasureTheory Alphabet intervalIntegral
variable [regime : Policy] {e : ℝ}

namespace Pooled
variable (V : Prices)

def cube : List (Step ℚ) :=
  [⟨504/1000,732/1000,484/1000⟩,⟨79/1000,879/1000,1⟩]

def second (n : ℕ) : ℚ := if n=2 then 1 else 0
def first (n : ℕ) : ℚ := if n=1 then -1 else 0

set_option maxHeartbeats 1000000 in
omit regime in
lemma costs : 12718140366/10000000000 ≤ total (18/100) cube second ∧
    total (18/100) cube first ≤ -9508560913/10000000000 := by decide +kernel

theorem cube_bound :
    let u := 2*V.val (interval 0.18)
    0.9508560913*u + 1.2718140366 ≤ (2+(u-1)/0.18)*u^2 := by
  let f : ℚ := 18/100
  let u := 2*V.val (interval f)
  have hf : 0 < (f:ℝ) := by norm_num [f]
  have hf' : (f:ℝ) ≤ 0.4 := by norm_num [f]
  have hu : 0 < u := mul_pos (by norm_num)
    ((show (0:ℝ)<1/2 by norm_num).trans_le (V.interval_lower hf.le))
  have h : ∀ S ∈ cube.map Step.real, S.Good := by
    simp only [cube,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl) <;> norm_num [Step.real,Step.Good]
  have hw (n) : (second n:ℝ) - first n*u ≤ u^2 / u^n := by
    by_cases h₁ : n=1
    · rw [h₁]; norm_num [second,first]; field_simp; exact le_rfl
    by_cases h₂ : n=2
    · rw [h₂,div_self (by positivity)]; norm_num [second,first]
    simpa [second,first,h₁,h₂] using (show 0 ≤ u^2/u^n by positivity)
  obtain ⟨T,ht⟩ := weighted V hf hf' h (u^2) (sq_nonneg _) _ hw
  rw [total_line] at ht
  have hh := T.quotient hf (by linarith) 1 0
  change 1+(f:ℝ)*(J 1 0 T.earn-2) ≤ u at hh
  have ha : 1.2718140366 ≤ (↑(total f cube second:ℚ):ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr costs.1
    norm_num at hh ⊢
    exact hh
  have hb : (↑(total f cube first:ℚ):ℝ) ≤ -0.9508560913 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr costs.2
    norm_num at hh ⊢
    exact hh
  have hv : (f:ℝ) = 0.18 := by norm_num [f]
  dsimp only
  rw [← hv]
  change 0.9508560913*u + 1.2718140366 ≤ (2+(u-1)/(f:ℝ))*u^2
  have hu' : J 1 0 T.earn ≤ 2+(u-1)/(f:ℝ) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hf]
    linarith only [hh]
  apply le_trans _ (mul_le_mul_of_nonneg_right hu' (sq_nonneg u))
  rw [mul_comm (J 1 0 T.earn)]
  apply le_trans _ ht
  rw [sub_eq_add_neg,← neg_mul,add_comm]
  exact add_le_add ha (mul_le_mul_of_nonneg_right (by linarith only [hb]) hu.le)

lemma cube_gain : 1.02466 < 2*V.val (interval 0.18) := by
  let u := 2*V.val (interval 0.18)
  have hu : 1 ≤ u := by unfold u; linarith [V.interval_lower (by norm_num : (0:ℝ) ≤ 0.18)]
  by_contra! h
  change u ≤ 1.02466 at h
  have h₁ : 2+(u-1)/0.18 ≤ 2.137 := by norm_num at h ⊢; linarith
  have h₂ : u^2 ≤ 1.02466*u := by nlinarith
  have hh : 0.9508560913*u + 1.2718140366 ≤ (2+(u-1)/0.18)*u^2 := cube_bound V
  linarith only [hh,mul_le_mul_of_nonneg_right h₁ (sq_nonneg u),h₂,h]

end Pooled
end
end Shannon.Probe
