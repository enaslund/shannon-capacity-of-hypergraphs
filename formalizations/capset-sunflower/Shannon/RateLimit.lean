module

public import Shannon.CodeGrowth

@[expose] public section

/-!
# Capacity as an ordinary limit

The n-th root of the largest code size tends to capacity. The same proof
covers ordinary sunflower-free families, where discarding the antichain
condition costs at most a factor n+1.
-/

namespace Shannon
open Filter Topology

variable {α : Type} {H : Weak α}

/-- Cardinalities attained at length n. -/
def codeSizes (H : Weak α) (n : ℕ) : Set ℕ :=
  {k | ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α), IsCode H w ∧ k = @Fintype.card ι f}

/-- Cardinalities of sunflower-free families on an n-element ground set. -/
def sunflowerSizes (n : ℕ) : Set ℕ :=
  {k | ∃ (ι : Type) (f : Fintype ι) (F : ι → Set (Fin n)), SunflowerFree F ∧ k = @Fintype.card ι f}

variable [Nonempty α] [Fintype α]

private theorem size_limit (diag : ∀ a, H a a a) (s : ℕ → Set ℕ)
    (incl : ∀ n, codeSizes H n ⊆ s n)
    (bound : ∀ n, 0 < n → ∀ k ∈ s n, (k : ℝ) ≤ (n + 1 : ℝ) * capacity H ^ n) :
    Tendsto (fun n => (↑(sSup (s n)) : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (capacity H)) := by
  have one (n) : 1 ∈ s n :=
    incl n ⟨Fin 1, inferInstance, fun _ _ => Classical.arbitrary α,
      fun _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, rfl⟩
  have finite (n) (hn : 0 < n) : BddAbove (s n) := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((n + 1 : ℝ) * capacity H ^ n)
    exact ⟨m, fun k hk => Nat.cast_le.mp ((bound n hn k hk).trans hm.le)⟩
  have pos : 0 < capacity H := zero_lt_one.trans_le (one_le_capacity diag)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases h : 1 ≤ b
    · filter_upwards [eventually_gt_atTop 0, eventually_large_codes h hb] with n hn hn'
      obtain ⟨ι, f, w, hw, hk⟩ := hn'
      apply lt_of_pow_lt_pow_left₀ n (by positivity)
      rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne']
      exact hk.trans_le (Nat.cast_le.mpr (le_csSup (finite n hn) (incl n ⟨ι, f, w, hw, rfl⟩)))
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (lt_of_not_ge h).trans_le (Real.one_le_rpow (by
      exact_mod_cast le_csSup (finite n hn) (one n)) (by positivity))
  · intro b hb
    -- Exponential growth of (b / capacity H)^n absorbs the n+1 layers.
    have h := (one_lt_div pos).mpr hb
    have t := (tendsto_pow_const_div_const_pow_of_one_lt 1 h).add
      (tendsto_pow_const_div_const_pow_of_one_lt 0 h)
    filter_upwards [eventually_gt_atTop 0,
      t.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) + 0 < 1))]
      with n hn hsmall
    have upper := bound n hn _ (Nat.sSup_mem ⟨_, one n⟩ (finite n hn))
    apply lt_of_pow_lt_pow_left₀ n (pos.trans hb).le
    rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne']
    apply upper.trans_lt
    simp only [pow_one, pow_zero, ← add_div] at hsmall
    rwa [div_lt_one (by positivity), div_pow, lt_div_iff₀ (by positivity)] at hsmall

/-- The supremum of all code rates is also the limit of the best rate at each length. -/
theorem code_rate_tendsto (diag : ∀ a, H a a a) :
    Tendsto (fun n => (↑(sSup (codeSizes H n)) : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (capacity H)) := by
  apply size_limit diag _ (fun _ => Set.Subset.rfl)
  rintro n hn _ ⟨ι, f, w, hw, rfl⟩
  have h := hw.card_le_capacity_pow diag hn
  exact h.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans h) (by simp))

/-- The exponential growth constant of ordinary sunflower-free families equals Θ(S₂). -/
theorem sunflower_rate_tendsto :
    Tendsto (fun n => (↑(sSup (sunflowerSizes n)) : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (capacity S2)) := by
  apply size_limit (by unfold S2; decide) sunflowerSizes
  · rintro n _ ⟨ι, f, w, hw, rfl⟩
    exact ⟨ι, f, _, hw.sunflowerFree, rfl⟩
  rintro n hn _ ⟨ι, f, F, hF, rfl⟩
  exact hF.card_le hn

end Shannon
