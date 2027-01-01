module

public import CompleteGraph.PreciseTable
public import CompleteGraph.AlphaBounds

/-!
# Reading the two endpoints

The numerical specializations use independent rational literals. Both
integers are checked by kernel reduction. A single threshold in word
length suffices for every alphabet size, since the lower column stays
constant beyond the final row.
-/

public section
namespace Shannon.Complete
open Filter

theorem alpha_precise_intervals :
    ∀ᶠ d : ℕ in atTop, ∀ n : ℕ, 4 ≤ n →
      ((preciseDigits n : ℝ) / 10^15)^d < (alpha n d : ℝ) ∧
      (alpha n d : ℝ) < ((upperDigits n : ℝ) / 10^15)^d := by
  have h : ∀ᶠ d : ℕ in atTop, ∀ n ∈ Set.Icc 4 512,
      ((preciseDigits n : ℝ) / 10^15)^d < (alpha n d : ℝ) := by
    apply (eventually_all_finite (Set.finite_Icc (4 : ℕ) 512)).mpr
    rintro n ⟨lo, _⟩
    have : NeZero n := ⟨by omega⟩
    exact alpha_lower (by positivity) (precise_lower lo)
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with d hd pos
  intro n hn
  refine ⟨?_, alpha_upper_table hn pos⟩
  rcases le_total n 512 with le|ge
  · exact hd n ⟨hn, le⟩
  have e : preciseDigits n = preciseDigits 512 := by
    have len := Ladder.length
    simp only [preciseDigits, Ladder.logFloor, ite_eq_right (show n ≠ 4 by omega),
      ite_eq_right (show (512 : ℕ) ≠ 4 by decide),
      List.take_of_length_le (show Ladder.moves.length ≤ n - 4 by omega),
      List.take_of_length_le (show Ladder.moves.length ≤ 512 - 4 by omega)]
  rw [e]
  exact (hd 512 ⟨by decide, le_rfl⟩).trans_le (by exact_mod_cast alpha_mono ge d)

private theorem row {n : ℕ} {x y : ℝ} (a b : ℕ)
    (e : 4 ≤ n ∧ preciseDigits n = a ∧ upperDigits n = b)
    (values : (a : ℝ) / 10^15 = x ∧ (b : ℝ) / 10^15 = y) :
    x < k n ∧ k n < y := by
  rw [← values.1, ← values.2, ← e.2.1, ← e.2.2]
  exact precise_interval e.1

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem interval_4 : 2.441271042380505 < k 4 ∧ k 4 < 3.494075659390222 :=
  ⟨four_refined, upper_four⟩

theorem interval_5 : 2.547825616157385 < k 5 ∧ k 5 < 4.155876207173069 :=
  ⟨five_refined, upper_five⟩

theorem interval_6 : 2.629403860106988 < k 6 ∧ k 6 < 4.755081724803428 :=
  row 2629403860106988 4755081724803428 (by decide +kernel) (by norm_num)

theorem interval_7 : 2.693724619772891 < k 7 ∧ k 7 < 5.302393540636391 :=
  row 2693724619772891 5302393540636391 (by decide +kernel) (by norm_num)

theorem interval_8 : 2.74647075521646 < k 8 ∧ k 8 < 5.806769841224131 :=
  row 2746470755216460 5806769841224131 (by decide +kernel) (by norm_num)

theorem interval_9 : 2.790432340107149 < k 9 ∧ k 9 < 6.275475648965431 :=
  row 2790432340107149 6275475648965431 (by decide +kernel) (by norm_num)

theorem interval_10 : 2.827363597157237 < k 10 ∧ k 10 < 6.607452135084 :=
  row 2827363597157237 6607452135084000 (by decide +kernel) (by norm_num)

theorem interval_11 : 2.858593165801435 < k 11 ∧ k 11 < 6.901144519169 :=
  row 2858593165801435 6901144519169000 (by decide +kernel) (by norm_num)

theorem interval_12 : 2.885305772869207 < k 12 ∧ k 12 < 7.173195086806 :=
  row 2885305772869207 7173195086806000 (by decide +kernel) (by norm_num)

theorem interval_13 : 2.908377834679966 < k 13 ∧ k 13 < 7.419695310537 :=
  row 2908377834679966 7419695310537000 (by decide +kernel) (by norm_num)

theorem interval_14 : 2.928325730777562 < k 14 ∧ k 14 < 7.648269150939 :=
  row 2928325730777562 7648269150939000 (by decide +kernel) (by norm_num)

theorem interval_15 : 2.945608653185484 < k 15 ∧ k 15 < 7.864810371021 :=
  row 2945608653185484 7864810371021000 (by decide +kernel) (by norm_num)

theorem interval_16 : 2.960741571500384 < k 16 ∧ k 16 < 8.070232088962 :=
  row 2960741571500384 8070232088962000 (by decide +kernel) (by norm_num)

theorem interval_17 : 2.974157958109531 < k 17 ∧ k 17 < 8.269322245022 :=
  row 2974157958109531 8269322245022000 (by decide +kernel) (by norm_num)

theorem interval_18 : 2.986103150761327 < k 18 ∧ k 18 < 8.459204826362 :=
  row 2986103150761327 8459204826362000 (by decide +kernel) (by norm_num)

theorem interval_19 : 2.996881543294099 < k 19 ∧ k 19 < 8.640206184333 :=
  row 2996881543294099 8640206184333000 (by decide +kernel) (by norm_num)

theorem interval_20 : 3.006669665081089 < k 20 ∧ k 20 < 8.812886447705 :=
  row 3006669665081089 8812886447705000 (by decide +kernel) (by norm_num)

theorem interval_21 : 3.015577936172202 < k 21 ∧ k 21 < 8.978168987368 :=
  row 3015577936172202 8978168987368000 (by decide +kernel) (by norm_num)

theorem interval_22 : 3.023704813242526 < k 22 ∧ k 22 < 9.137316385945 :=
  row 3023704813242526 9137316385945000 (by decide +kernel) (by norm_num)

theorem interval_23 : 3.031137186045813 < k 23 ∧ k 23 < 9.295074894648 :=
  row 3031137186045813 9295074894648000 (by decide +kernel) (by norm_num)

theorem interval_24 : 3.03795494431808 < k 24 ∧ k 24 < 9.45069933439 :=
  row 3037954944318080 9450699334390000 (by decide +kernel) (by norm_num)

theorem interval_25 : 3.044215099508392 < k 25 ∧ k 25 < 9.596984529698 :=
  row 3044215099508392 9596984529698000 (by decide +kernel) (by norm_num)

theorem interval_26 : 3.04997244073424 < k 26 ∧ k 26 < 9.969108324073773 :=
  row 3049972440734240 9969108324073773 (by decide +kernel) (by norm_num)

theorem interval_30 : 3.068991209958427 < k 30 ∧ k 30 < 10.504614388177038 :=
  row 3068991209958427 10504614388177038 (by decide +kernel) (by norm_num)

theorem interval_32 : 3.076601567822858 < k 32 ∧ k 32 < 10.753026436941449 :=
  row 3076601567822858 10753026436941449 (by decide +kernel) (by norm_num)

theorem interval_40 : 3.098476742051001 < k 40 ∧ k 40 < 11.647304939090766 :=
  row 3098476742051001 11647304939090766 (by decide +kernel) (by norm_num)

theorem interval_48 : 3.112434462977813 < k 48 ∧ k 48 < 12.421734883363297 :=
  row 3112434462977813 12421734883363297 (by decide +kernel) (by norm_num)

theorem interval_50 : 3.115180928883419 < k 50 ∧ k 50 < 12.60091898033459 :=
  row 3115180928883419 12600918980334590 (by decide +kernel) (by norm_num)

theorem interval_64 : 3.129088622437638 < k 64 ∧ k 64 < 13.732700102337857 :=
  row 3129088622437638 13732700102337857 (by decide +kernel) (by norm_num)

theorem interval_100 : 3.144825293563111 < k 100 ∧ k 100 < 16.010563646460989 :=
  row 3144825293563111 16010563646460989 (by decide +kernel) (by norm_num)

theorem interval_128 : 3.15019751698165 < k 128 ∧ k 128 < 17.414901555307676 :=
  row 3150197516981650 17414901555307676 (by decide +kernel) (by norm_num)

theorem interval_256 : 3.158044455083716 < k 256 ∧ k 256 < 22.010445125684431 :=
  row 3158044455083716 22010445125684431 (by decide +kernel) (by norm_num)

theorem interval_512 : 3.160826547546577 < k 512 ∧ k 512 < 27.772963507589735 :=
  row 3160826547546577 27772963507589735 (by decide +kernel) (by norm_num)

end Shannon.Complete
