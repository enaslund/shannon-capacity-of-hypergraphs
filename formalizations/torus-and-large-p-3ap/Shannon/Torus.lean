module

public import Shannon.Order
public import Shannon.Definitions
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

variable {d m : ℕ}

instance torusProbability (ι : Type) [Fintype ι] :
    IsProbabilityMeasure (volume : Measure (ι → UnitAddCircle)) where
  measure_univ := by rw [volume_pi, Measure.pi_univ]; simp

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

theorem Reducible.preimage {G H : Type} [Add G] [Add H] {E : Set H} (h : Reducible E)
    {f : G → H} (hi : Function.Injective f)
    (ha : ∀ {x y z}, x+z=y+y → f x+f z=f y+f y) : Reducible (f ⁻¹' E) := by
  classical
  intro F hF hn
  obtain ⟨_,hy,good⟩ := h (F.image f) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact hF hx) (hn.image _)
  obtain ⟨y,hyF,rfl⟩ := Finset.mem_image.mp hy
  exact ⟨y,hyF,fun x hx z hz e => hi <|
    good _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hz) (ha e)⟩

theorem Reducible.preimage_grid [NeZero m] {E : Set (Torus d)} (h : Reducible E)
    (t : Torus d) : Reducible (grid (m := m) t ⁻¹' E) :=
  h.preimage (grid_injective t) (grid_ap t)

theorem sample_reducible [NeZero m] {E : Set (Torus d)} (hE : MeasurableSet E)
    (h : ∀ t, Reducible (grid (m := m) t ⁻¹' E)) :
    ∃ s : Finset (Fin d → ZMod m), Reducible (s : Set (Fin d → ZMod m)) ∧
      (m:ℝ)^d * volume.real E ≤ s.card := by
  obtain ⟨t,s,hs,hn⟩ := sample_grid m hE
  exact ⟨s,fun _ hf => h t _ (hf.trans fun x hx => hs x hx),hn⟩

theorem transfer_from_grids [NeZero m] (hm : Odd m) (hd : 0 < d)
    {E : Set (Torus d)} (hE : MeasurableSet E) (h : ∀ t, Reducible (grid (m := m) t ⁻¹' E)) :
    volume.real E ^ (d⁻¹ : ℝ) ≤ capacity (P m) / m := by
  obtain ⟨s,hs,hn⟩ := sample_reducible (m := m) hE h
  have h₁ := hn.trans (hs.grid_bound hm hd s (Set.Subset.refl _))
  have hp := one_le_capacity (P_diag m)
  have hm' : 0 < m := NeZero.pos m
  apply le_of_pow_le_pow_left₀ hd.ne' (by positivity)
  rw [Real.rpow_inv_natCast_pow measureReal_nonneg hd.ne', div_pow, le_div_iff₀ (by positivity),
    mul_comm]
  exact h₁

theorem Reducible.transfer [NeZero m] (hm : Odd m) (hd : 0 < d)
    {E : Set (Torus d)} (hE : MeasurableSet E) (h : Reducible E) :
    volume.real E ^ (d⁻¹ : ℝ) ≤ capacity (P m) / m :=
  transfer_from_grids hm hd hE h.preimage_grid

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

theorem half_of_grids {q : ℕ} {E : Set (Torus d)} (hd : 0 < d) (hq : 0 < q)
    (hE : MeasurableSet E)
    (h : ∀ (m : ℕ) [NeZero m], Odd m → q.Coprime m → ∀ t, Reducible (grid (m := m) t ⁻¹' E)) :
    volume.real E ≤ 1/2 := by
  by_contra! hh
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / (2*volume.real E-1))
  let m := 1+2*(n*q)
  have hm : Odd m := ⟨n*q,Nat.add_comm _ _⟩
  have : NeZero m := ⟨by unfold m; omega⟩
  have hc : q.Coprime m := by
    unfold m
    rw [← mul_assoc,Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right q
  obtain ⟨s,hr,hs'⟩ := sample_reducible hE (h m hm hc)
  have hu : 2*(s.card:ℝ) ≤ (m:ℝ)^d+1 := by exact_mod_cast hr.half_grid hm s
  have hl : n ≤ m ^ d :=
    (show n ≤ m by unfold m; have := Nat.le_mul_of_pos_right n hq; omega).trans
      (Nat.le_self_pow hd.ne' m)
  have hb := (div_lt_iff₀ (by linarith : 0 < 2*volume.real E-1)).mp
    (hn.trans_le (Nat.cast_le.mpr hl))
  push_cast at hb
  linarith

theorem Reducible.half (hd : 0 < d) {E : Set (Torus d)}
    (hE : MeasurableSet E) (h : Reducible E) : volume.real E ≤ 1/2 :=
  half_of_grids hd one_pos hE fun _ _ _ _ => h.preimage_grid

/-- Every sufficiently small step occurs in a set of positive measure.
A compact subset still overlaps both of its small translates. -/
theorem small_steps {E : Set (Torus d)} (hE : MeasurableSet E) (h₀ : volume E ≠ 0) :
    ∀ᶠ h in 𝓝 (0 : Torus d), ∃ x ∈ E, h + x ∈ E ∧ -h + x ∈ E := by
  obtain ⟨K, hK, hc, hp⟩ :=
    hE.exists_lt_isCompact_of_ne_top (measure_ne_top _ _) (pos_of_ne_zero h₀)
  have ev := eventually_nhds_zero_measure_vadd_sdiff_lt (μ := volume) hc hc.isClosed
    (ENNReal.half_pos hp.ne').ne'
  have hn : Tendsto (fun h : Torus d => -h) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun h : Torus d => h) (𝓝 0) (𝓝 0) from tendsto_id).neg
  filter_upwards [ev, hn.eventually ev] with h hl hr
  by_contra hex
  let bad (a : Torus d) := (fun x => a + x) ⁻¹' ((a +ᵥ K) \ K)
  have sub : K ⊆ bad h ∪ bad (-h) := by
    intro x hx
    by_cases hy : h + x ∈ K
    · exact Or.inr ⟨Set.mem_vadd_set.mpr ⟨x,hx,rfl⟩,
        fun hz => hex ⟨x,hK hx,hK hy,hK hz⟩⟩
    · exact Or.inl ⟨Set.mem_vadd_set.mpr ⟨x,hx,rfl⟩,hy⟩
  have hle := (measure_mono (μ := volume) sub).trans (measure_union_le _ _)
  unfold bad at hle
  rw [measure_preimage_add, measure_preimage_add] at hle
  exact (not_lt_of_ge hle) ((ENNReal.add_lt_add hl hr).trans_eq (ENNReal.add_halves _))

/-- The nullity assertion holds even if equal endpoints are allowed. -/
theorem distinct_free_null (hd : 0 < d) {E : Set (Torus d)} (hE : MeasurableSet E)
    (h : ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, x+z=y+y → x=z) : volume E = 0 := by
  by_contra h₀
  let u (t : ℝ) : Torus d := fun _ => (t : UnitAddCircle)
  have ht : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous u := by unfold u; fun_prop
    simpa [u] using! (c.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo 0 (1/2) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨t,⟨ha,hb⟩,x,hx,hl,hr⟩ := (small.and (ht.eventually (small_steps hE h₀))).exists
  have hu : u t = -u t := add_right_cancel (h _ hl _ hx _ hr
    (by rw [add_add_add_comm,add_neg_cancel,zero_add]))
  have h₁ : t+t ∈ Set.Ico (0:ℝ) (0+1) := ⟨by linarith,by linarith⟩
  have h₂ : (0:ℝ) ∈ Set.Ico (0:ℝ) (0+1) := by simp
  have e : u t + u t = 0 := eq_neg_iff_add_eq_zero.mp hu
  have : t+t = 0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico h₁ h₂).mp
    (by simpa [u] using congrFun e ⟨0,hd⟩)
  linarith

theorem ap_free_null (hd : 0 < d) {E : Set (Torus d)} (hE : MeasurableSet E)
    (h : ThreeAPFree E) : volume E = 0 :=
  distinct_free_null hd hE fun x hx y hy z hz e => by
    obtain rfl := h hx hy hz e
    exact (add_left_cancel e).symm

end Shannon


