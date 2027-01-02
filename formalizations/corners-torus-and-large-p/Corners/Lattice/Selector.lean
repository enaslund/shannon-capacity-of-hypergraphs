module

public import Corners.Ball.Grid

/-! # A selector in the unit ball with a separated finite quotient -/

public section
noncomputable section
namespace Corners.Lattice
open MeasureTheory Set Ball Riesz Real

variable {n d : ℕ} {R D : ℝ}

private lemma covol (hR : 0 < R) (hD : 0 < D) (θ : Vec n)
    (e : D = 8 * vol (n+1) R) :
    volume.real {u | shear hD θ (R • u) ∈ cube (n+1)} = 8 * vol (n+1) 1 := by
  have hc : volume (cube (n+1)) = 1 := by
    have k := (cube_preserves (n+1)).measure_preimage
      (s := univ) MeasurableSet.univ.nullMeasurableSet
    simpa using k
  have hs := (shear_vol hD θ).measure_preimage (cube_measurable _).nullMeasurableSet
  change volume.real ((fun u : Vec (n+1) => R • u) ⁻¹' (shear hD θ ⁻¹' cube (n+1))) = _
  rw [measureReal_def, Measure.addHaar_preimage_smul volume hR.ne',hs,
    Measure.smul_apply,hc,smul_eq_mul,mul_one,Module.finrank_pi,Fintype.card_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_ofReal hD.le,
    abs_of_pos (by positivity),e,scale_unit _ hR.le]
  field_simp

private lemma rescale (hR : 0 < R) {A : Set (Vec d)}
    (hA : (8 * vol d R)^2 * (ballRatio d/256) ≤ volume.real (sumsIn A A A)) :
    let E := (fun x : Vec d => R • x) ⁻¹' A
    vol d 1 ^ 2 * ballRatio d / 4 ≤ volume.real (sumsIn E E E) := by
  intro E
  have t : sumsIn E E E =
      (fun x : Vec d × Vec d => R • x) ⁻¹' sumsIn A A A := by
    ext z
    simp [sumsIn,E,smul_add]
  have : (volume : Measure (Vec d × Vec d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Vec d)) (volume : Measure (Vec d))
  rw [t,measureReal_def,Measure.addHaar_preimage_smul volume hR.ne',
    Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,pow_add,← sq,
    abs_of_pos (by positivity),ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
    le_inv_mul_iff₀ (by positivity)]
  rw [scale_unit _ hR.le] at hA
  exact le_trans (le_of_eq (by ring)) hA

/-- L gives coordinates modulo the smaller lattice. The larger lattice is
the inverse image of the embedded group. -/
theorem selector {G : Type*} [AddCommGroup G] [Fintype G] (hd : 2 ≤ d)
    {s : Fin d → G} (hs : AddSubgroup.closure (range s) = ⊤) :
    ∃ (L : Vec d ≃L[ℝ] Vec d) (j : G →+ Torus d) (E : Set (Vec d)),
      Function.Injective j ∧ volume.real (L ⁻¹' cube d) = 8 * vol d 1 ∧
      (∀ g u, project d (L u) = j g → u ≠ 0 →
        (Fintype.card G:ℝ)^(-1 / (d:ℝ)) < rad u) ∧
      MeasurableSet E ∧ InjOn (fun u => project d (L u)) E ∧
      (∀ u ∈ E, rad u ^ 2 ∈ Icc (exp (-6/d)) 1) ∧
      vol d 1 ^ 2 * ballRatio d / 4 ≤ volume.real (sumsIn E E E) := by
  obtain _|n := d
  · omega
  obtain ⟨j,hj⟩ := embed hs
  let P := (Fintype.card G:ℝ)^((↑(n+1:ℕ):ℝ)⁻¹)
  have hP : 1 ≤ P := one_le_rpow (by exact_mod_cast Fintype.card_pos) (by positivity)
  have he : P^(n+1) = (Fintype.card G:ℝ) := rpow_inv_natCast_pow (by positivity) (by omega)
  obtain ⟨R,D,hD,θ,hR,e,hsep,h⟩ := select (n := n) (a := j) (by omega) Fintype.card_pos rfl
    (fun i => by rw [← map_nsmul,card_nsmul_eq_zero,map_zero]) hP he
  let A := keep R hD θ
  let E := (fun x : Vec (n+1) => R • x) ⁻¹' A
  let f := (linear hD θ).toRealLinearMap (shear_continuous hD θ)
  let F := LinearEquiv.ofBijective f.toLinearMap (shear hD θ).bijective
  let L := ((LinearEquiv.smulOfNeZero ℝ _ R hR.ne').trans F).toContinuousLinearEquiv
  refine ⟨L,j,E,hj,covol hR hD θ e,?_,(keep_meas _ _ _).preimage (by fun_prop),?_,?_,?_⟩
  · intro g u hu hu'
    rw [neg_div,one_div,rpow_neg (by positivity)]
    change P⁻¹ < rad u
    by_contra! h
    have b : R • u ∈ disk (n+1) (R/P) := by
      change rad (R • u) ≤ _
      rw [rad_scale hR.le,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left h hR.le
    exact smul_ne_zero hR.ne' hu' (hsep g _ b hu)
  · intro x hx y hy he
    exact smul_right_injective _ hR.ne' (hy.2 _ hx.1.2 he)
  · intro u hu
    have h : R • u ∈ rim (n+1) R (width (n+1)) := hu.1
    obtain ⟨b,c⟩ := h
    rw [rad_scale hR.le,mul_pow,show -4*width (n+1) = -6 / (↑(n+1:ℕ):ℝ) by
      unfold width; field_simp; ring,mul_comm (R^2)] at b
    rw [rad_scale hR.le] at c
    exact ⟨le_of_mul_le_mul_right b (sq_pos_of_pos hR),
      pow_le_one₀ (rad_nn _) (le_of_mul_le_mul_left (c.trans_eq (mul_one R).symm) hR)⟩
  · exact rescale hR (A := A) (by rw [← e]; exact h)

/-- The preimage of the embedded finite group modulo the original
lattice is isomorphic to that group. -/
lemma quotient {G : Type*} [AddCommGroup G] (L : Vec d ≃L[ℝ] Vec d)
    (j : G →+ Torus d) (hj : Function.Injective j) :
    let f := (project d).comp L.toLinearEquiv.toLinearMap.toAddMonoidHom
    let Γ := j.range.comap f
    Nonempty (Γ ⧸ (f.comp Γ.subtype).ker ≃+ G) := by
  intro f Γ
  have he : (f.comp Γ.subtype).range = j.range := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      exact u.property
    · intro h
      have e : f (L.symm (section0 d x)) = x := by
        change project d (L (L.symm _)) = _
        rw [L.apply_symm_apply,project_section]
      exact ⟨⟨_,show f (L.symm (section0 d x)) ∈ j.range by rwa [e]⟩,e⟩
  let a := AddEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ e => hj (congrArg Subtype.val e),j.rangeRestrict_surjective⟩
  exact ⟨(QuotientAddGroup.quotientKerEquivRange _).trans
    ((AddEquiv.addSubgroupCongr he).trans a.symm)⟩

end Corners.Lattice
