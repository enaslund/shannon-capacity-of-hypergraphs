module

public import Shannon.WebModel
public import Shannon.WebIntervals

@[expose] public section

/-!
# Bounds for the fixed selector prices and the dimension-five fraction
-/
namespace Shannon.Web.Model
open Tensor (Global)
open Target Selector Shannon.Web.Interval

variable {V : Global cap} {k : ℝ}

private theorem unlog_eq {x : ℝ} (hx : 0 < x) : unlog (rightBound x) = x := by
  rw [unlog,rightBound,div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne',Real.exp_log hx]

private theorem initial_box : Holds (tip V) (1,11) := by
  have h₁ : 4 ≤ Target.K V 4 4 2 := ternary.lower V ![4,4,2] 0
  have h₂ := K_upper V 4 4 2 (by norm_num) (by norm_num) (by norm_num)
  have hp : 1 ≤ tip V := ordered.lower V ![Target.K V 4 4 2,1] 1
  have he := ordered.upper V (w := ![Target.K V 4 4 2,1])
    (by intro i; fin_cases i <;> simp; linarith)
  have ht : tip V ≤ Target.K V 4 4 2 + 1 := by
    simpa [tip,S,Fin.sum_univ_two] using he
  norm_num [Holds]
  exact ⟨hp,by linarith⟩

private lemma unlog_input {x : ℝ} {r : Band} (h : Holds x r) (hx : 0 < x) :
    Holds (unlog (rightBound x)) r := by rwa [unlog_eq hx]

private lemma signed_box {x : ℝ} {r : ℚ} (h : Holds x (1,r)) :
    Holds (pair V x) (12, r+12) := by
  have hn : 0 < x := lt_of_lt_of_le (by norm_num) h.2.1
  have h₁ : 12 ≤ pair V x := signed.lower V ![12,x,x] 0
  have h₂ : pair V x ≤ 12+x := Layer.pair_le V (by norm_num) hn
  norm_num [Holds]
  exact ⟨h₁,by linarith [h.2.2]⟩

private lemma recover_pos {x : ℝ} {r s : ℚ} (h : Holds x (r,s)) (hr : 0 < r) :
    Holds (unlog (rightBound x)) (r,s) :=
  unlog_input h (lt_of_lt_of_le (Rat.cast_pos.mpr hr) h.2.1)

variable (hk : k ∈ Set.Icc (0.096354:ℝ) 0.25)
include hk

private lemma slope_box : Holds (unlog (rightBound k)) (0,1/4) := by
  rw [unlog_eq (by linarith [hk.1] : 0 < k)]
  norm_num [Holds]
  constructor <;> linarith [hk.1,hk.2]

private theorem selector_box (a : Role) {x y : ℝ}
    (hx : Holds (unlog x) (params a).1) (hy : Holds (unlog y) (params a).2.1) :
    Holds (selectPrice V k a x y) (1,(params a).2.2) := by
  apply program_box
  intro j
  fin_cases j
  · exact slope_box hk
  · exact hx
  · exact hy
  · norm_num [Holds,ranges]
  · norm_num [Holds,ranges]

theorem H_box : Holds (H V k) (1,37) :=
  selector_box hk .H (recover_pos initial_box (by decide)) (slope_box hk)

theorem I_box : Holds (I V k) (1,43) :=
  selector_box hk .I (recover_pos initial_box (by decide)) (slope_box hk)

theorem M_box : Holds (M V k) (12,49) := by
  have h := signed_box (V := V) (H_box (V := V) hk)
  norm_num [Holds] at h
  norm_num [M,Holds]
  constructor <;> linarith

theorem a_box : Holds (a V k) (12,234) := by
  have h := M_box (V := V) hk
  norm_num [Holds] at h
  have hx : Holds (9*M V k/2) (1,222) := by norm_num [Holds]; constructor <;> linarith
  simpa only [show (222:ℚ)+12=234 by norm_num] using! signed_box (V := V) hx

theorem i_box : Holds (i V k) (12,55) := by
  simpa only [show (43:ℚ)+12=55 by norm_num] using!
    signed_box (V := V) (I_box (V := V) hk)

theorem T_box : Holds (T V k) (1,210) :=
  selector_box hk .T (recover_pos (M_box hk) (by decide)) (recover_pos (i_box hk) (by decide))

theorem t_box : Holds (t V k) (12,222) := by
  simpa only [show (210:ℚ)+12=222 by norm_num] using!
    signed_box (V := V) (T_box (V := V) hk)

theorem W_box : Holds (W V k) (1,740) :=
  selector_box hk .W (recover_pos (t_box hk) (by decide)) (recover_pos (a_box hk) (by decide))

theorem s_box : Holds (s V k) (12,752) := by
  simpa only [show (740:ℚ)+12=752 by norm_num] using!
    signed_box (V := V) (W_box (V := V) hk)

theorem B_box : Holds (B V k) (1,780) :=
  selector_box hk .B (recover_pos (t_box hk) (by decide)) (slope_box hk)

theorem b_box : Holds (b V k) (12,792) := by
  simpa only [show (780:ℚ)+12=792 by norm_num] using!
    signed_box (V := V) (B_box (V := V) hk)

theorem C_box : Holds (C V k) (1,2900) :=
  selector_box hk .C (recover_pos (s_box hk) (by decide)) (recover_pos (b_box hk) (by decide))

theorem c_box : Holds (c V k) (12,2912) := by
  simpa only [show (2900:ℚ)+12=2912 by norm_num] using!
    signed_box (V := V) (C_box (V := V) hk)

theorem O_box : Holds (O V k) (1,2900) :=
  selector_box hk .O (recover_pos (s_box hk) (by decide)) (slope_box hk)

theorem o_box : Holds (o V k) (12,2912) := by
  simpa only [show (2900:ℚ)+12=2912 by norm_num] using!
    signed_box (V := V) (O_box (V := V) hk)

theorem D_box : Holds (D V k) (1,11500) :=
  selector_box hk .D (recover_pos (c_box hk) (by decide)) (recover_pos (o_box hk) (by decide))

theorem d_box : Holds (d V k) (12,11512) := by
  simpa only [show (11500:ℚ)+12=11512 by norm_num] using!
    signed_box (V := V) (D_box (V := V) hk)

theorem rank_box : 0 ≤ fraction V k ∧ fraction V k ≤ 1/2 := by
  have h := d_box (V := V) hk
  norm_num [Holds] at h
  rw [fraction,selected]
  norm_num [p₄]
  constructor <;> linarith

theorem U6_box : Holds (input V (d V k) 0) (1,50000) := by
  have h := d_box (V := V) hk
  norm_num [Holds] at h
  norm_num [Holds,input,CapFull.extend,CapFull.later,adjust,p₄]
  constructor <;> linarith

theorem v6_box : Holds (atRank V (d V k) 1) (12,50012) := by
  simpa only [show (50000:ℚ)+12=50012 by norm_num] using!
    signed_box (V := V) (U6_box (V := V) hk)

theorem U7_box : Holds (input V (d V k) 1) (1,210000) := by
  have h := v6_box (V := V) hk
  norm_num [Holds] at h
  change Holds (CapFull.extend 7 (atRank V (d V k) 1)) (1,210000)
  norm_num [Holds,CapFull.extend]
  constructor <;> linarith

theorem v7_box : Holds (atRank V (d V k) 2) (12,210012) := by
  simpa only [show (210000:ℚ)+12=210012 by norm_num] using!
    signed_box (V := V) (U7_box (V := V) hk)

theorem U8_box : Holds (input V (d V k) 2) (1,900000) := by
  have h := v7_box (V := V) hk
  norm_num [Holds] at h
  change Holds (CapFull.extend 8 (atRank V (d V k) 2)) (1,900000)
  norm_num [Holds,CapFull.extend]
  constructor <;> linarith

theorem v8_box : Holds (atRank V (d V k) 3) (12,900012) := by
  simpa only [show (900000:ℚ)+12=900012 by norm_num] using!
    signed_box (V := V) (U8_box (V := V) hk)

theorem U9_box : Holds (input V (d V k) 3) (1,4000000) := by
  have h := v8_box (V := V) hk
  norm_num [Holds] at h
  change Holds (CapFull.extend 9 (atRank V (d V k) 3)) (1,4000000)
  norm_num [Holds,CapFull.extend]
  constructor <;> linarith

theorem v9_box : Holds (atRank V (d V k) 4) (12,4000012) := by
  simpa only [show (4000000:ℚ)+12=4000012 by norm_num] using!
    signed_box (V := V) (U9_box (V := V) hk)

omit hk in
private lemma log_box {x : ℝ} {a b : ℚ} (h : Holds x (a,b))
    (ha : 1 ≤ a) (hb : b ≤ 2^40) : |rightBound x| ≤ 40 := by
  have hx : 1 ≤ x := le_trans (by exact_mod_cast ha : (1:ℝ) ≤ a) h.2.1
  have hy : x ≤ 2^40 := h.2.2.trans (by exact_mod_cast hb : (b:ℝ) ≤ 2^40)
  have hl := Real.log_le_log (zero_lt_one.trans_le hx) hy
  rw [Real.log_pow,Nat.cast_ofNat] at hl
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rw [rightBound,abs_of_nonneg (div_nonneg (Real.log_nonneg hx) hp.le)]
  exact (div_le_iff₀ hp).mpr hl

/-- Bounds for the scalar columns of the extended ledger. -/
def band : ℕ → Band
  | 11 => (1,37)
  | 12 => (12,49)
  | 13 => (12,234)
  | 14 => (1,43)
  | 15 => (12,55)
  | 16 => (1,210)
  | 17 => (12,222)
  | 18 => (1,740)
  | 19 => (12,752)
  | 20 => (1,780)
  | 21 => (12,792)
  | 22 => (1,2900)
  | 23 => (12,2912)
  | 24 => (1,11500)
  | 25 => (12,11512)
  | 26 => (1,50000)
  | 27 => (12,50012)
  | 28 => (1,210000)
  | 29 => (12,210012)
  | 30 => (1,900000)
  | 31 => (12,900012)
  | 32 => (1,4000000)
  | 33 => (12,4000012)
  | 34 => (1,2900)
  | 35 => (12,2912)
  | _ => (1,1)

set_option maxHeartbeats 2000000 in
theorem scalar_box : ∀ j, Holds (scalar V k j) (band j) ∧ 1 ≤ (band j).1 ∧ (band j).2 ≤ 2^40
  | 11 => ⟨H_box (V := V) hk, by decide, by decide⟩
  | 12 => ⟨M_box (V := V) hk, by decide, by decide⟩
  | 13 => ⟨a_box (V := V) hk, by decide, by decide⟩
  | 14 => ⟨I_box (V := V) hk, by decide, by decide⟩
  | 15 => ⟨i_box (V := V) hk, by decide, by decide⟩
  | 16 => ⟨T_box (V := V) hk, by decide, by decide⟩
  | 17 => ⟨t_box (V := V) hk, by decide, by decide⟩
  | 18 => ⟨W_box (V := V) hk, by decide, by decide⟩
  | 19 => ⟨s_box (V := V) hk, by decide, by decide⟩
  | 20 => ⟨B_box (V := V) hk, by decide, by decide⟩
  | 21 => ⟨b_box (V := V) hk, by decide, by decide⟩
  | 22 => ⟨C_box (V := V) hk, by decide, by decide⟩
  | 23 => ⟨c_box (V := V) hk, by decide, by decide⟩
  | 24 => ⟨D_box (V := V) hk, by decide, by decide⟩
  | 25 => ⟨d_box (V := V) hk, by decide, by decide⟩
  | 26 => ⟨U6_box (V := V) hk, by decide, by decide⟩
  | 27 => ⟨v6_box (V := V) hk, by decide, by decide⟩
  | 28 => ⟨U7_box (V := V) hk, by decide, by decide⟩
  | 29 => ⟨v7_box (V := V) hk, by decide, by decide⟩
  | 30 => ⟨U8_box (V := V) hk, by decide, by decide⟩
  | 31 => ⟨v8_box (V := V) hk, by decide, by decide⟩
  | 32 => ⟨U9_box (V := V) hk, by decide, by decide⟩
  | 33 => ⟨v9_box (V := V) hk, by decide, by decide⟩
  | 34 => ⟨O_box (V := V) hk, by decide, by decide⟩
  | 35 => ⟨o_box (V := V) hk, by decide, by decide⟩
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | _+36 => by
    norm_num [Holds,scalar,band]

theorem logs_box (j : ℕ) : |logs V k j| ≤ 40 := by
  obtain ⟨h,ha,hb⟩ := scalar_box (V := V) hk j
  exact log_box h ha hb

end Shannon.Web.Model
