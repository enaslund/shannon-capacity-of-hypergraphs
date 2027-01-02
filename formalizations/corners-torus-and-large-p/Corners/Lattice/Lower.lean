module

public import Corners.Lattice.Domain

/-! # A common section, with control of the original Euclidean metric -/

@[expose] public section
noncomputable section
namespace Corners
open MeasureTheory Set Ball Corners.Lattice

variable {G : Type*} {P : ℝ}

def Geometric (R P : ℝ) {d : ℕ} (j : G → Torus d) (S : Block d) : Prop :=
  ∃ (φ : Vec d →+ Torus d) (u : Torus d → Vec d), Measurable u ∧
    (∀ x, φ (u x) = x) ∧ (∀ i z, z ∈ disk d (R/P) → φ z = j i → z = 0) ∧
    ∀ x y, (x,y) ∈ S → (u x,u y) ∈ triangles d R (width d) ∧ u x+u y = u (x+y)

theorem geometric {d : ℕ} [Fintype G] [Nonempty G] (hd : 2 ≤ d) (j : G → Torus d)
    (hj : ∀ i, Fintype.card G • j i = 0) (hp : 1 ≤ P) (he : P^d = Fintype.card G) :
    ∃ (S : Block d) (R : ℝ), 0 < R ∧ MeasurableSet S ∧ Common S ∧
      ballRatio d / 256 ≤ volume.real S ∧ Geometric R P j S := by
  obtain _|n := d
  · omega
  obtain ⟨R,D,hD,θ,hR,_,h₀,h⟩ := select (n := n) (by omega) Fintype.card_pos rfl hj hp he
  let A := keep R hD θ
  let L := shear hD θ
  let E := L '' A
  let φ := (project (n+1)).comp (linear hD θ)
  have hE : MeasurableSet E := L.measurableSet_image.mpr (keep_meas _ _ _)
  have hi : InjOn (project _) E := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    exact congrArg L (hy.2 x hx.1.2 he)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Vec (n+1)) R).exists_bound_of_continuousOn
    (shear_continuous hD θ).continuousOn
  have hb : ∀ z ∈ E, ‖z‖ ≤ M := by
    rintro _ ⟨x,hx,rfl⟩
    apply hM
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hR.le).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact (le_rad x i).trans hx.1.2
  obtain ⟨S,a,hS,ha,hs,he⟩ := domain hE hi hb
  let u : Torus (n+1) → Vec (n+1) := L.symm ∘ a
  have eq (x) : L (u x) = a x := L.apply_symm_apply _
  have hu {x} (hx : a x ∈ E) : u x ∈ rim (n+1) R (width (n+1)) := by
    obtain ⟨z,hz,ez⟩ := hx
    have e : u x = z := L.injective ((eq x).trans ez.symm)
    exact e.symm ▸ hz.1
  have had (x y) : L (x+y) = L x + L y := shear_add _ _ _ _
  refine ⟨S,R,hR,hS,⟨a,ha,fun x y h => (he x y h).2⟩,?_,
    φ,u,L.symm.measurable.comp ha.1,?_,?_,?_⟩
  · apply le_trans _ hs
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hD)
    rw [← shear_pair hD θ (sumsIn_measurable hE hE hE)]
    have e : Prod.map L L ⁻¹' sumsIn E E E = sumsIn A A A := by
      ext z
      change L z.1 ∈ L '' A ∧ L z.2 ∈ L '' A ∧ L z.1 + L z.2 ∈ L '' A ↔ _
      simp only [← had,L.injective.mem_set_image]
      rfl
    rw [e]
    exact h
  · intro x
    change project _ (L (u x)) = x
    rw [eq]
    exact funext fun i => (ha.2.2 x i).trans (one_smul _ _)
  · exact h₀
  · intro x y hxy
    obtain ⟨⟨h₁,h₂,h₃⟩,e⟩ := he x y hxy
    change a x+a y = _ at e
    have h' : u x+u y = u (x+y) := L.injective (by rw [had,eq,eq,eq,e])
    refine ⟨⟨hu h₁,hu h₂,?_⟩,h'⟩
    change u x+u y ∈ _
    rw [h']
    exact hu (by rw [← e]; exact h₃)

end Corners
