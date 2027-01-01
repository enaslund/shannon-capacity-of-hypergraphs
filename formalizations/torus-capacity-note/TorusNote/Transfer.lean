module

public import TorusNote.Pullback
public import TorusNote.Trim

@[expose] public section

/-!
## From one integer example to the torus

We can lose an arbitrarily small amount of density and enlarge the step
threshold by an arbitrarily small amount. The multiplier and the torus
set are allowed to depend on those two tolerances.
-/

noncomputable section
namespace TorusNote
open Model Shannon Finset Filter MeasureTheory
open scoped Topology BigOperators Classical

variable {n : ℕ} {A : Set ℤ} {θ : Torus n} {β δ r η : ℝ}

lemma density_margin (hA : HasDensity A β) (C : ℕ) (hη : 0 < η) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ R : ℕ, ∀ᶠ i : ℕ in (along : Filter ℕ),
      (β-η) * (2*((i:ℝ)+R)+1) + ζ * (cyclic C).size i ≤ (window A i).card := by
  let ζ : ℝ := (η/2)/(2*(C:ℝ)+1)
  have hζ : 0 < ζ := by unfold ζ; positivity
  refine ⟨ζ,hζ,fun R => ?_⟩
  apply Eventually.filter_mono along_le
  have htop : Tendsto (fun i : ℕ => 2*(i:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ))
      (fun i => by linarith [Nat.cast_nonneg (α := ℝ) i]) tendsto_natCast_atTop_atTop
  filter_upwards [hA.eventually (lt_mem_nhds (show β-η/4 < β by linarith)),
    htop.eventually (eventually_ge_atTop ((β-η)*(2*R)/(η/4)))] with i hi hj
  have hsize : ((cyclic C).size i:ℝ) ≤ (2*(C:ℝ)+1)*(2*(i:ℝ)+1) := by
    exact_mod_cast cyclic_upper C i
  have he := mul_le_mul_of_nonneg_left hsize hζ.le
  rw [← mul_assoc,show ζ*(2*(C:ℝ)+1) = η/2 by unfold ζ; field_simp] at he
  have h₁ := (lt_div_iff₀ (by positivity : 0 < 2*(i:ℝ)+1)).mp hi
  have h₂ := (div_le_iff₀ (by positivity : 0 < η/4)).mp hj
  linarith

theorem transfer (hδ : 0 < δ) (hA : HasDensity A β) (hθ : Generic θ)
    (hs : StepBound A θ δ) (hr : 0 < r) (hη : 0 < η) :
    ∃ (q : ℕ) (K : Set (Torus n)), 0 < q ∧ MeasurableSet K ∧
      β-η ≤ volume.real K ∧ SmallSteps q (δ+6*r) K := by
  obtain ⟨C,hCr⟩ := exists_nat_gt (1/r)
  have hC : 0 < C := Nat.cast_pos.mp (lt_trans (by positivity) hCr)
  rw [div_lt_iff₀ hr] at hCr
  obtain ⟨ζ,hζ,hm⟩ := density_margin hA C hη
  obtain ⟨s,ρ,hE,hρ,hcore⟩ := regular_subset (signal_values C A) (distinguished C θ) hr hζ
  obtain ⟨γ,hγ⟩ := phase_limit s
  let a : Fin n → s := fun j => ⟨rounded C (θ j),hE (mem_image.mpr ⟨j,mem_univ _,rfl⟩)⟩
  have ha (j) : γ (a j) = θ j :=
    tendsto_nhds_unique (tendsto_pi_nhds.mp hγ (a j)) (rounded_limit hC (θ j))
  obtain ⟨q,L,hq,hL,hcoord,hrel⟩ := torus_section hθ a ha
  let α := min r (ρ/5)
  have hα : 0 < α := lt_min hr (by positivity)
  have hαρ : 4*α < ρ := by have hl : α ≤ ρ/5 := min_le_right _ _; linarith
  obtain ⟨R,hR⟩ := phase_cover hγ hL hrel hα
  obtain ⟨i,⟨V,hV⟩,hcov,hi⟩ := (hcore.and (hR.and (hm R))).exists
  have hiV : retained A V ⊆ Icc (-(i:ℤ)) i :=
    fun x hx => mem_Icc.mpr (mem_window.mp (mem_filter.mp hx).1).1
  obtain ⟨b,hb⟩ := average_translate (R := R) hiV (tile_measurable hL α i) hcov
  refine ⟨q,_,hq,section_measurable (tile_measurable hL α i) b,?_,
    pullback_steps hδ hC hCr hr hs hV a (fun _ => rfl) hcoord hα hαρ (min_le_left _ _) b⟩
  have hmass := hV.mass
  rw [signal_mean hC] at hmass
  have hpos : 0 < ((cyclic C).size i:ℝ) := Nat.cast_pos.mpr ((cyclic C).positive i)
  have hc := (div_le_iff₀ hpos).mp hmass
  rw [add_mul,div_mul_cancel₀ _ hpos.ne'] at hc
  have hv : (V.card:ℝ) ≤ (retained A V).card := Nat.cast_le.mpr (retained_card hV.inside)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*((i:ℝ)+R)+1)
  linarith

end TorusNote
