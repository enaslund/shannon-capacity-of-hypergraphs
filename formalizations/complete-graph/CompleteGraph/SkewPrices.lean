module

public import CompleteGraph.SkewTable

@[expose] public section

/-! # Unequal prices with a common threshold -/

noncomputable section
namespace Shannon.Complete.Trial.Table.Skew
open Real Finset

theorem u_pos : 0 < u := by norm_num [u]
theorem v_pos : 0 < v := by norm_num [v]

def totalLog (n : ℕ) := 2*(log n-log v) + (log n-log u)

def shortPower (n : ℕ) := 3*(log n-log v)/totalLog n

def longPower (n : ℕ) := 3*(log n-log u)/totalLog n

theorem prices {n : ℕ} (hn : 4 ≤ n) :
    0 < u/n ∧ u/n < 1 ∧ 0 < v/n ∧ v/n < 1 := by
  have h : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  refine ⟨div_pos u_pos hp,(div_lt_one hp).mpr ?_,div_pos v_pos hp,(div_lt_one hp).mpr ?_⟩
  · unfold u; linarith
  · unfold v; linarith

theorem equalized {n : ℕ} (hn : 4 ≤ n) :
    0 < shortPower n ∧ 0 < longPower n ∧
    shortPower n + shortPower n + longPower n = 3 ∧
    (u/n)^shortPower n = (v/n)^longPower n := by
  have q : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith only [q]
  have hu := log_lt_log u_pos (show u < n by unfold u; linarith only [q])
  have hv := log_lt_log v_pos (show v < n by unfold v; linarith only [q])
  have hd : 0 < totalLog n := by unfold totalLog; linarith
  unfold shortPower longPower
  refine ⟨div_pos (mul_pos (by norm_num) (sub_pos.mpr hv)) hd,
    div_pos (mul_pos (by norm_num) (sub_pos.mpr hu)) hd, ?_, ?_⟩
  · field_simp
    unfold totalLog
    ring
  · rw [rpow_def_of_pos (div_pos u_pos hp),rpow_def_of_pos (div_pos v_pos hp),
      log_div u_pos.ne' hp.ne',log_div v_pos.ne' hp.ne']
    congr 1
    ring

variable {P : Profiles} {d : Deck}

theorem M_pos (h : Checked P d) (a b : ℝ) : 0 < M P d a b := by
  let f := fun z : Lane Shape => (charge P z.shape z.mark:ℝ) / scale
  have hf (z : Lane Shape) : 0 < f z := div_pos (charge_pos _ _ _) scale_pos
  have g (i : Index d) : 0 < f (d.get i).a ^ a * f (d.get i).b ^ a * f (d.get i).c ^ b :=
    mul_pos (mul_pos (rpow_pos_of_pos (hf _) _) (rpow_pos_of_pos (hf _) _))
      (rpow_pos_of_pos (hf _) _)
  obtain ⟨i,hi,hp⟩ := exists_ne_zero_of_sum_ne_zero ((sum_eq h).trans_ne one_ne_zero)
  exact sum_pos' (fun j _ => mul_nonneg (mix_nn j) (g j).le)
    ⟨i,hi,mul_pos ((mix_nn i).lt_of_ne (Ne.symm hp)) (g i)⟩

lemma cost_le (h : Checked P d) (b : Bool) {n : ℕ} (hn : 4 ≤ n) {y : ℝ}
    (he : y = if b then v else u) :
    height (law h.counts b) long * (1-y/n) + density (law h.counts b)*n*(y/n) ≤ 1 := by
  have hpos : 0 ≤ y := by rw [he];split;exact v_pos.le;exact u_pos.le
  have nn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hg : 0 ≤ height (law h.counts b) long := by
    rw [height_eq]
    exact div_nonneg (Nat.cast_nonneg _) scale_pos.le
  have z := costs h b
  rw [← he] at z
  rw [mul_assoc _ (n:ℝ),mul_div_cancel₀ _ nn.ne']
  linarith only [z,mul_nonneg hg (div_nonneg hpos nn.le)]

end Shannon.Complete.Trial.Table.Skew
