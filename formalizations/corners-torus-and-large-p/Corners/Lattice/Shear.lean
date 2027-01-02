module

public import Corners.Ball.Volume
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# An elementary random family of lattices

In dimension n+1 the periods are (Dk, kθ + m), where k and m are integral.
The first coordinate has mesh D. The remaining coordinates are sheared
by a vector whose reduction modulo one is uniform on the n-torus.
-/

@[expose] public section
noncomputable section
namespace Corners.Lattice
open MeasureTheory Set Ball
open scoped ENNReal

variable {n : ℕ} {D R : ℝ}

def tilt (hD : 0 < D) (θ : Vec n) : ℝ × Vec n ≃ᵐ ℝ × Vec n where
  toFun z := (z.1/D, z.2 - (z.1/D) • θ)
  invFun z := (D*z.1, z.2 + z.1 • θ)
  left_inv z := by simp [mul_comm D, hD.ne']
  right_inv z := by simp [hD.ne']
  measurable_toFun := by
    change Measurable (fun z : ℝ × Vec n => (z.1/D, z.2 - (z.1/D) • θ))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : ℝ × Vec n => (D*z.1, z.2 + z.1 • θ))
    fun_prop

def shear (hD : 0 < D) (θ : Vec n) : Vec (n+1) ≃ᵐ Vec (n+1) :=
  ((coords n).trans (tilt hD θ)).trans (coords n).symm

lemma shear_add (hD : 0 < D) (θ : Vec n) (x y : Vec (n+1)) :
    shear hD θ (x+y) = shear hD θ x + shear hD θ y := by
  apply (coords n).injective
  simp only [shear,coords_add,MeasurableEquiv.trans_apply,MeasurableEquiv.apply_symm_apply]
  ext <;> simp [tilt,add_div,add_smul]; ring

def linear (hD : 0 < D) (θ : Vec n) : Vec (n+1) →+ Vec (n+1) :=
  AddMonoidHom.mk' (shear hD θ) (shear_add hD θ)

lemma joint_shear (hD : 0 < D) :
    Measurable (fun p : Vec n × Vec (n+1) => shear hD p.1 p.2) := by
  simp only [shear,MeasurableEquiv.trans_apply]
  apply (coords n).symm.measurable.comp
  unfold tilt
  change Measurable (fun p : Vec n × Vec (n+1) => ((coords n p.2).1/D,
    (coords n p.2).2 - ((coords n p.2).1/D) • p.1))
  fun_prop

lemma joint_inv (hD : 0 < D) :
    Measurable (fun p : Vec n × Vec (n+1) => (shear hD p.1).symm p.2) := by
  refine (coords n).symm.measurable.comp (show Measurable (fun p : Vec n × Vec (n+1) => (D*(coords n p.2).1,
    (coords n p.2).2 + (coords n p.2).1 • p.1)) from ?_)
  fun_prop

lemma shear_vol (hD : 0 < D) (θ : Vec n) :
    MeasurePreserving (shear hD θ) volume (ENNReal.ofReal D • volume) := by
  have hh : MeasurePreserving (fun x : ℝ => x/D) volume (ENNReal.ofReal D • volume) := by
    refine ⟨by fun_prop, ?_⟩
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs,show (fun x : ℝ => x/D) = (fun x => D⁻¹*x) from
      funext fun x => by ring,Real.volume_preimage_mul_left (inv_ne_zero hD.ne'),inv_inv,
      abs_of_pos hD,Measure.smul_apply,smul_eq_mul]
  have hm : MeasurePreserving (tilt hD θ) volume (ENNReal.ofReal D • volume) := by
    rw [Measure.volume_eq_prod,← Measure.prod_smul_left]
    exact hh.skew_product (g := fun t z => z - (t/D) • θ)
      (by unfold Function.uncurry; fun_prop)
      (Filter.Eventually.of_forall fun t => (measurePreserving_sub_right volume _).map_eq)
  have ht := (coords_vol n).symm (coords n)
  have hu : MeasurePreserving (coords n).symm (ENNReal.ofReal D • volume)
      (ENNReal.ofReal D • volume) :=
    ⟨ht.measurable,by rw [Measure.map_smul _ ht.measurable.aemeasurable,ht.map_eq]⟩
  exact hu.comp (hm.comp (coords_vol n))

lemma shear_pair (hD : 0 < D) (θ : Vec n) {E : Set (Vec (n+1) × Vec (n+1))}
    (hE : MeasurableSet E) :
    volume.real (Prod.map (shear hD θ) (shear hD θ) ⁻¹' E) = D^2 * volume.real E := by
  have h := (shear_vol hD θ).prod (shear_vol hD θ)
  rw [Measure.prod_smul_left,Measure.prod_smul_right] at h
  rw [Measure.volume_eq_prod,h.measureReal_preimage hE.nullMeasurableSet,
    measureReal_def,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hD.le,sq,mul_assoc]
  rfl

/-- No other point of the ball is in this coset. -/
def Alone (R : ℝ) (hD : 0 < D) (θ : Vec n) (x : Vec (n+1)) : Prop :=
  ∀ y ∈ disk (n+1) R, project _ (shear hD θ y) = project _ (shear hD θ x) → y = x

lemma alone_meas (R : ℝ) (hD : 0 < D) :
    MeasurableSet {z : Vec n × Vec (n+1) | Alone R hD z.1 z.2} := by
  have E (θ : Vec n) (x : Vec (n+1)) : Alone R hD θ x ↔
      ∀ g : Periods (n+1), (shear hD θ).symm (g + shear hD θ x) ∈ disk (n+1) R → g = 0 := by
    constructor
    · intro h g hg
      have k := h _ hg (by rw [MeasurableEquiv.apply_symm_apply,map_add,
        show project (n+1) g.val = 0 from g.property,zero_add])
      have t := congrArg (shear hD θ) k
      rw [MeasurableEquiv.apply_symm_apply] at t
      exact Subtype.ext (add_right_cancel (t.trans (zero_add _).symm))
    · intro h y hy he
      let g : Periods (n+1) := ⟨shear hD θ y - shear hD θ x,by
        rw [Periods,AddMonoidHom.mem_ker,map_sub,he,sub_self]⟩
      have hg : g.val + shear hD θ x = shear hD θ y := sub_add_cancel _ _
      have he' : g = 0 := h g (by rwa [hg,MeasurableEquiv.symm_apply_apply])
      rw [he',AddSubgroup.coe_zero,zero_add] at hg
      exact (shear hD θ).injective hg.symm
  simp_rw [E,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro g
  have ht := disk_meas (R := R) |>.preimage ((joint_inv hD).comp
    (measurable_fst.prodMk (measurable_const (a := g.val) |>.add (joint_shear hD))))
  by_cases hg : g = 0
  · simp [hg]
  · simp only [hg,imp_false]
    exact ht.compl

end Corners.Lattice
