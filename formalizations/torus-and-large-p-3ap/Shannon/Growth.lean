module

public import Shannon.Capacity

@[expose] public section

/-!
# Concatenation, padding and the limiting rate

The size attained in one good dimension is raised to the number of disjoint
copies that fit in a longer word. This absorbs the bounded padding cost.
-/

namespace Shannon
open Filter Topology

variable {α ι : Type} [Nonempty α] {H : Weak α} {m n q : ℕ}


/-- Concatenate q independent choices of a codeword and pad to length n. -/
theorem IsCode.concatenate {w : ι → Fin m → α} (hw : IsCode H w) (h : q * m ≤ n) :
    ∃ v : (Fin q → ι) → Fin n → α, IsCode H v := by
  let e : Fin q × Fin m ↪ Fin n := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)
  let v (x : Fin q → ι) := Function.extend e (fun i => w (x i.1) i.2)
    (fun _ => Classical.arbitrary α)
  have read (x) (i) (j) : v x (e (i, j)) = w (x i) j := e.injective.extend_apply _ _ _
  refine ⟨v, ?_⟩
  intro x y z h
  have h' (i) := hw (x i) (y i) (z i) (fun j => by simpa only [read] using h (e (i, j)))
  exact ⟨funext fun i => (h' i).1, funext fun i => (h' i).2⟩

/-- A strict lower bound for capacity gives codes in every sufficiently large dimension. -/
theorem eventually_large_codes {b : ℝ} (hb : 1 ≤ b) (h : b < capacity H) :
    ∀ᶠ n : ℕ in atTop, ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α),
      IsCode H w ∧ b ^ n < (Fintype.card ι : ℝ) := by
  obtain ⟨_, ⟨m, hm, ι, f, w, hw, rfl⟩, hr⟩ :=
    exists_lt_of_lt_csSup (s := rates H) ⟨1, one_mem_rates H⟩ h
  have hp : 0 < b := one_pos.trans_le hb
  have gain := pow_lt_pow_left₀ hr hp.le hm.ne'
  rw [Real.rpow_inv_natCast_pow (by positivity) hm.ne'] at gain
  have hg := (one_lt_div (pow_pos hp m)).mpr gain
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b ^ m) hg
  refine eventually_atTop.mpr ⟨k * m, fun n hn => ?_⟩
  obtain ⟨v, hv⟩ := hw.concatenate (Nat.div_mul_le_self n m)
  refine ⟨_, inferInstance, v, hv, ?_⟩
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hs := hk.trans_le (pow_le_pow_right₀ hg.le ((Nat.le_div_iff_mul_le hm).mpr hn))
  rw [div_pow, lt_div_iff₀ (by positivity)] at hs
  apply lt_of_le_of_lt (pow_le_pow_right₀ hb (Nat.lt_mul_div_succ n hm).le)
  rwa [pow_mul, pow_succ']

variable {p : ℕ}

theorem IsCode.threeAPFree {w : ι → Fin n → ZMod p} (h : IsCode (P p) w) :
    ThreeAPFree (Set.range w) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ he
  exact congrArg w (h i j k (fun t => congrFun he t)).1

theorem large_sets_of_lt_capacity {b : ℝ} (hb : 1 ≤ b) (h : b < capacity (P p)) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Set (Fin n → ZMod p), s.Finite ∧ ThreeAPFree s ∧ b ^ n < s.ncard := by
  apply (eventually_large_codes hb h).mono
  rintro n ⟨ι, f, w, hw, hsize⟩
  refine ⟨Set.range w, Set.finite_range w, hw.threeAPFree, ?_⟩
  rwa [Set.ncard_range_of_injective (hw.injective (P_diag p)), Nat.card_eq_fintype_card]

/-- Cardinalities attained at length n. -/
def codeSizes (H : Weak α) (n : ℕ) : Set ℕ :=
  {k | ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α), IsCode H w ∧ k = @Fintype.card ι f}

variable [Fintype α]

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


end Shannon
