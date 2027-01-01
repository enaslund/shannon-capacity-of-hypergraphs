module

public import Shannon.Lift

@[expose] public section

namespace Shannon
noncomputable section
open MeasureTheory Set

variable {n d e q : ℕ}

def groupT (n d : ℕ) : Torus (n*d) →+ (Fin n → Torus d) where
  toFun x i j := x (finProdFinEquiv (i,j))
  map_zero' := rfl
  map_add' _ _ := rfl

lemma groupT_preserves (n d : ℕ) : MeasurePreserving (groupT n d) := by
  have : BorelSpace (Fin n → Torus d) := Pi.borelSpace (X := fun _ : Fin n => Torus d)
  have : Measure.IsAddHaarMeasure (volume : Measure (Fin n → Torus d)) :=
    Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite
      (G := fun _ : Fin n => Torus d)
  apply AddMonoidHom.measurePreserving
  · change Continuous (fun x : Torus (n*d) => fun i j => x (finProdFinEquiv (i,j)))
    fun_prop
  · intro x
    refine ⟨fun i => Function.uncurry x (finProdFinEquiv.symm i),?_⟩
    funext i j
    change Function.uncurry x (finProdFinEquiv.symm (finProdFinEquiv (i,j))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · simp

def splitT (d e : ℕ) : Torus (d+e) →+ Torus d × Torus e where
  toFun x := (fun i => x (Fin.castAdd e i), fun i => x (Fin.natAdd d i))
  map_zero' := rfl
  map_add' _ _ := rfl

lemma splitT_preserves (d e : ℕ) : MeasurePreserving (splitT d e) :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin e => UnitAddCircle)).comp
    ((volume_measurePreserving_piCongrLeft (fun _ => UnitAddCircle)
      (finSumFinEquiv (m := d) (n := e))).symm _)

lemma pi_volume {α : Type} [MeasureSpace α] [SigmaFinite (volume : Measure α)]
    (E : Set α) (n : ℕ) :
    volume.real (univ.pi fun _ : Fin n => E) = volume.real E ^ n := by
  rw [measureReal_def, volume_pi, Measure.pi_pi]
  simp [measureReal_def]

def tensor (n : ℕ) (E : Set (Torus d)) :=
  groupT n d ⁻¹' (univ.pi fun _ => E)

lemma mem_tensor {E : Set (Torus d)} {x : Torus (n*d)} :
    x ∈ tensor n E ↔ ∀ i, groupT n d x i ∈ E := by
  simp [tensor,Set.mem_pi]

lemma tensor_measurable (n : ℕ) {E : Set (Torus d)} (h : MeasurableSet E) :
    MeasurableSet (tensor n E) :=
  (MeasurableSet.univ_pi fun _ => h).preimage (groupT_preserves n d).measurable

lemma tensor_volume (n : ℕ) {E : Set (Torus d)} (h : MeasurableSet E) :
    volume.real (tensor n E) = volume.real E ^ n := by
  rw [tensor,(groupT_preserves n d).measureReal_preimage
    (MeasurableSet.univ_pi fun _ => h).nullMeasurableSet,pi_volume]

lemma Lifts.tensor {E : Set (Torus d)} (h : Lifts q E) (n : ℕ) :
    Lifts q (Shannon.tensor n E) := by
  intro x hx y hy z hz he i
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  have hh := congrFun (congrArg (groupT n d) he) j
  exact h (mem_tensor.mp hx j) (mem_tensor.mp hy j) (mem_tensor.mp hz j) hh k

lemma Lifts.product {E : Set (Torus d)} {F : Set (Torus e)} (h : Lifts q E)
    (h' : Lifts q F) : Lifts q (splitT d e ⁻¹' E ×ˢ F) := by
  intro x hx y hy z hz he i
  obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective i
  · exact h hx.1 hy.1 hz.1 (congrArg (fun u => (splitT d e u).1) he) j
  · exact h' hx.2 hy.2 hz.2 (congrArg (fun u => (splitT d e u).2) he) j

lemma product_volume {E : Set (Torus d)} {F : Set (Torus e)} (h : MeasurableSet E)
    (h' : MeasurableSet F) :
    volume.real (splitT d e ⁻¹' E ×ˢ F) = volume.real E * volume.real F := by
  rw [(splitT_preserves d e).measureReal_preimage (h.prod h').nullMeasurableSet]
  exact measureReal_prod_prod E F

def halfBox (q d : ℕ) : Set (Torus d) :=
  univ.pi (fun _ => (fun x => q • x) ⁻¹' band 0 1)

lemma halfBox_measurable (q d : ℕ) : MeasurableSet (halfBox q d) :=
  MeasurableSet.univ_pi fun _ => (band_open 0 1).measurableSet.preimage (by fun_prop)

lemma halfBox_volume (hq : 0 < q) (d : ℕ) :
    volume.real (halfBox q d) = (1/2 : ℝ)^d := by
  rw [halfBox,pi_volume,(nsmul_preserves hq).measureReal_preimage
    (band_open 0 1).measurableSet.nullMeasurableSet, band_volume (by norm_num)]
  norm_num

lemma half_lifts (q d : ℕ) : Lifts q (halfBox q d) := by
  intro x hx y hy z hz e i
  have get (u : Torus d) (hu : u ∈ halfBox q d) : frac (q • u i) ∈ Ioo (0:ℝ) (1/2) := by
    obtain ⟨r,⟨a,b⟩,hr⟩ := hu i (mem_univ _)
    change angle r = q • u i at hr
    rw [← hr,angle_apply,frac_coe (by constructor <;> linarith)]
    constructor <;> linarith
  have hx' := get x hx
  have hy' := get y hy
  have hz' := get z hz
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
    (by constructor <;> linarith [hx'.1,hx'.2,hz'.1,hz'.2])
    (by constructor <;> linarith [hy'.1,hy'.2])).mp
  rw [AddCircle.coe_add,AddCircle.coe_add,coe_frac,coe_frac,coe_frac,← smul_add,← smul_add]
  exact congrArg (q • ·) (congrFun e i)


/-- Arbitrary dimensions by using a final half box. -/
lemma Lifts.pad {E : Set (Torus d)} (h : Lifts q E) (hd : 0 < d) (hq : 0 < q)
    (hE : MeasurableSet E) (n : ℕ) :
    ∃ F : Set (Torus n), MeasurableSet F ∧ Lifts q F ∧
      (1/2:ℝ)^d * (volume.real E ^ (d⁻¹ : ℝ))^n ≤ volume.real F := by
  suffices hh : ∀ a b : ℕ, b < d →
      ∃ F : Set (Torus (a*d+b)), MeasurableSet F ∧ Lifts q F ∧
        (1/2:ℝ)^d * (volume.real E ^ (d⁻¹ : ℝ))^(a*d+b) ≤ volume.real F by
    have aux := hh (n/d) (n%d) (Nat.mod_lt _ hd)
    rw [Nat.div_add_mod' n d] at aux
    exact aux
  intro a b hb
  have h₁ := tensor_measurable a hE
  have h₂ := halfBox_measurable q b
  refine ⟨_,(h₁.prod h₂).preimage (splitT_preserves _ _).measurable,
    (h.tensor a).product (half_lifts q b),?_⟩
  rw [product_volume h₁ h₂, tensor_volume a hE, halfBox_volume hq b, pow_add,
    mul_comm a d,pow_mul,Real.rpow_inv_natCast_pow measureReal_nonneg hd.ne',mul_comm]
  exact mul_le_mul
    (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity)
        (Real.rpow_le_one measureReal_nonneg measureReal_le_one (by positivity))))
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb.le) (by positivity) (by positivity)

end
end Shannon
