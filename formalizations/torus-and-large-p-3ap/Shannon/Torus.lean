module

public import Shannon.Order
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel

/-!
# Translated grids and measure bounds

All volumes are product Haar probabilities on ℝ/ℤ. An entire grid moves by
one common translation. The choice with at least the mean number of hits
works for the finite-set definition of reducibility, with no regularity
assumption on a removal order.
-/

@[expose] public section
noncomputable section
namespace Shannon
open MeasureTheory Filter Topology
open scoped Pointwise

abbrev Torus (d : ℕ) := Fin d → UnitAddCircle

variable {d m : ℕ}

instance torusProbability (ι : Type) [Fintype ι] :
    IsProbabilityMeasure (volume : Measure (ι → UnitAddCircle)) where
  measure_univ := by rw [volume_pi, Measure.pi_univ]; simp

/-- A translated copy of the m-torsion subgroup. -/
def grid [NeZero m] (t : Torus d) (x : Fin d → ZMod m) : Torus d :=
  fun i => ZMod.toAddCircle (x i) + t i

theorem grid_injective [NeZero m] (t : Torus d) :
    Function.Injective (grid (m := m) t) := by
  intro x y h
  exact funext fun i => ZMod.toAddCircle_inj.mp (add_right_cancel (congrFun h i))

theorem grid_ap [NeZero m] (t : Torus d) {x y z : Fin d → ZMod m} (h : x + z = y + y) :
    grid t x + grid t z = grid t y + grid t y := by
  funext i
  have e : x i + z i = y i + y i := congrFun h i
  simp only [Pi.add_apply, grid, add_add_add_comm _ (t i), ← map_add, e]

/-- No measurability in the grid variables is needed. -/
theorem sample_grid (m : ℕ) [NeZero m] {E : Set (Torus d)} (hE : MeasurableSet E) :
    ∃ (t : Torus d) (s : Finset (Fin d → ZMod m)),
      (∀ x ∈ s, grid t x ∈ E) ∧ (m : ℝ) ^ d * volume.real E ≤ s.card := by
  classical
  let f := E.indicator (1 : Torus d → ℝ)
  have hf : Integrable f := (integrable_const (1 : ℝ)).indicator hE
  let u (x : Fin d → ZMod m) (i : Fin d) := ZMod.toAddCircle (x i)
  have h (x) (_ : x ∈ Finset.univ) := hf.comp_add_left (u x)
  obtain ⟨t,ht⟩ := exists_integral_le (integrable_finsetSum _ h)
  rw [integral_finsetSum _ h] at ht
  simp_rw [integral_add_left_eq_self] at ht
  have ff : (∫ y, f y) = volume.real E := integral_indicator_one hE
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    nsmul_eq_mul, Nat.cast_pow, ff] at ht
  refine ⟨t, Finset.univ.filter (fun x => grid t x ∈ E),
    fun _ hx => (Finset.mem_filter.mp hx).2, ?_⟩
  rw [Finset.card_filter, Nat.cast_sum]
  apply ht.trans (le_of_eq _)
  apply Finset.sum_congr rfl
  intro x _
  change E.indicator 1 (grid t x) = _
  by_cases hx : grid t x ∈ E <;> simp [hx]

theorem Reducible.preimage_grid [NeZero m] {E : Set (Torus d)} (h : Reducible E)
    (t : Torus d) : Reducible (grid (m := m) t ⁻¹' E) := by
  classical
  intro F hF hn
  obtain ⟨_, hy, good⟩ := h (F.image (grid t)) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hF hx) (hn.image _)
  obtain ⟨y,hyF,rfl⟩ := Finset.mem_image.mp hy
  exact ⟨y, hyF, fun x hx z hz e => grid_injective t <|
    good _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hz) (grid_ap t e)⟩

theorem Reducible.transfer [NeZero m] (hm : Odd m) (hd : 0 < d)
    {E : Set (Torus d)} (hE : MeasurableSet E) (h : Reducible E) :
    volume.real E ^ (d⁻¹ : ℝ) ≤ capacity (P m) / m := by
  obtain ⟨t,s,hs,hn⟩ := sample_grid m hE
  have h₁ := hn.trans ((h.preimage_grid t).grid_bound hm hd s (fun x hx => hs x hx))
  have hp := one_le_capacity (P_diag m)
  have hm' : 0 < m := NeZero.pos m
  apply le_of_pow_le_pow_left₀ hd.ne' (by positivity)
  rw [Real.rpow_inv_natCast_pow measureReal_nonneg hd.ne', div_pow, le_div_iff₀ (by positivity),
    mul_comm]
  exact h₁

/-- Reflection in the first deleted point injects the remaining points into the complement. -/
theorem Reducible.half_grid [NeZero m] (hm : Odd m) (s : Finset (Fin d → ZMod m))
    (h : Reducible (s : Set (Fin d → ZMod m))) : 2 * s.card ≤ m ^ d + 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp
  obtain ⟨y,hy,good⟩ := h s (by rfl) hn
  have hcard : (s.erase y).card ≤ sᶜ.card := by
    apply Finset.card_le_card_of_injOn (fun x => y + y - x)
    · intro x hx
      obtain ⟨hne,hx⟩ := Finset.mem_erase.mp hx
      apply Finset.mem_compl.mpr
      intro hz
      have he : x = y + y - x := good x hx (y + y - x) hz (by rw [add_comm, sub_add_cancel])
      have hx' := eq_sub_iff_add_eq.mp he
      exact hne (funext fun i => odd_cancel hm _ _ (congrFun hx' i))
    · exact fun _ _ _ _ h => sub_right_injective h
  have hs := Finset.card_le_univ s
  rw [Finset.card_erase_of_mem hy, Finset.card_compl] at hcard
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcard hs
  omega

theorem Reducible.half (hd : 0 < d) {E : Set (Torus d)}
    (hE : MeasurableSet E) (h : Reducible E) : volume.real E ≤ 1 / 2 := by
  by_contra! hh
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (2 * volume.real E - 1))
  let m := 2*n+1
  have hm : Odd m := ⟨n,rfl⟩
  have : NeZero m := ⟨by unfold m; omega⟩
  obtain ⟨t,s,hs,hsize⟩ := sample_grid m hE
  have hr : Reducible (s : Set (Fin d → ZMod m)) :=
    fun F hf => h.preimage_grid t F (hf.trans fun x hx => hs x hx)
  have hc : 2 * (s.card : ℝ) ≤ (m : ℝ) ^ d + 1 := by exact_mod_cast hr.half_grid hm s
  have hm' : n ≤ m ^ d := (show n ≤ m by unfold m; omega).trans (Nat.le_self_pow hd.ne' m)
  have hl := (div_lt_iff₀ (by linarith : 0 < 2 * volume.real E - 1)).mp
    (hn.trans_le (Nat.cast_le.mpr hm'))
  push_cast at hl
  linarith

/-- Measurable sets with no nonconstant progression have zero measure.
A positive compact subset would overlap both of its small translates. -/
theorem ap_free_null (hd : 0 < d) {E : Set (Torus d)} (hE : MeasurableSet E)
    (h : ThreeAPFree E) : volume E = 0 := by
  by_contra h₀
  obtain ⟨K, hK, hc, hp⟩ :=
    hE.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) (pos_of_ne_zero h₀)
  let u (t : ℝ) : Torus d := fun _ => (t : UnitAddCircle)
  have ht : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous u := by unfold u; fun_prop
    simpa [u] using! (c.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
  have ev := eventually_nhds_zero_measure_vadd_sdiff_lt (μ := volume) hc hc.isClosed
    (ENNReal.half_pos hp.ne').ne'
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hn : Tendsto (fun t => -u t) (𝓝[>] 0) (𝓝 0) := by simpa using ht.neg
  obtain ⟨t,⟨ha,hb⟩,hl,hr⟩ := (small.and ((ht.eventually ev).and (hn.eventually ev))).exists
  have hu : u t ≠ 0 := by
    intro e
    have h₁ : t ∈ Set.Ico (0:ℝ) (0+1) := ⟨ha.le, by simpa using hb⟩
    have h₂ : (0:ℝ) ∈ Set.Ico (0:ℝ) (0+1) := by simp
    exact ha.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico h₁ h₂).mp
      (by simpa [u] using congrFun e ⟨0,hd⟩))
  let bad (a : Torus d) := (fun x => a + x) ⁻¹' ((a +ᵥ K) \ K)
  have sub : K ⊆ bad (u t) ∪ bad (-u t) := by
    intro x hx
    by_cases hy : u t + x ∈ K
    · right
      refine ⟨Set.mem_vadd_set.mpr ⟨x,hx,rfl⟩, ?_⟩
      intro hz
      change -u t + x ∈ K at hz
      have he := h (hK hy) (hK hx) (hK hz) (by rw [add_add_add_comm, add_neg_cancel, zero_add])
      exact hu (add_right_cancel (he.trans (zero_add x).symm))
    · exact Or.inl ⟨Set.mem_vadd_set.mpr ⟨x,hx,rfl⟩, hy⟩
  have hle := (measure_mono (μ := volume) sub).trans (measure_union_le _ _)
  unfold bad at hle
  rw [measure_preimage_add, measure_preimage_add] at hle
  exact (not_lt_of_ge hle) ((ENNReal.add_lt_add hl hr).trans_eq (ENNReal.add_halves _))

end Shannon
