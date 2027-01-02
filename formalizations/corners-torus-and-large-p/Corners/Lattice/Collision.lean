module

public import Corners.Lattice.Shear

/-! # Collisions are controlled by the volumes of parallel slices -/

@[expose] public section
noncomputable section
namespace Corners.Lattice
open MeasureTheory Set Ball
open scoped ENNReal

variable {n : ℕ} {R D t : ℝ}

def slice (n : ℕ) (R t : ℝ) : Set (Vec n) :=
  (fun x => (coords n).symm (t,x)) ⁻¹' disk (n+1) R

lemma slice_meas : MeasurableSet (slice n R t) :=
  disk_meas.preimage (by fun_prop)

lemma in_slice {x : Vec (n+1)} (hx : x ∈ disk (n+1) R) :
    (coords n x).2 ∈ slice n R (coords n x).1 := by
  change (coords n).symm (coords n x) ∈ disk _ _
  rwa [MeasurableEquiv.symm_apply_apply]

lemma slice_inj (hr : 2*R < 1) : InjOn (project n) (slice n R t) := by
  intro x hx y hy he
  have h {z : Vec n} (hz : z ∈ slice n R t) : rad z ≤ R := by
    have h : rad ((coords n).symm (t,z)) ≤ R := hz
    have h' := rad_pair t z
    nlinarith [rad_nn ((coords n).symm (t,z)),rad_nn z]
  funext i
  refine sub_eq_zero.mp (short_zero ?_ ?_)
  · rw [AddCircle.coe_sub]; exact sub_eq_zero.mpr (congrFun he i)
  · linarith [abs_sub (x i) (y i),(le_rad x i).trans (h hx),(le_rad y i).trans (h hy)]

lemma shear_coords (hD : 0 < D) (θ : Vec n) (x : Vec (n+1)) :
    coords n (shear hD θ x) =
      ((coords n x).1 / D, (coords n x).2 - ((coords n x).1 / D) • θ) := by
  simp only [shear,MeasurableEquiv.trans_apply,MeasurableEquiv.apply_symm_apply]
  rfl

/-- Multiplication by M makes all the fractional levels of an M-torsion
coset integral, so every nonzero one has a uniform horizontal shift. -/
def slope (M : ℕ) (θ : Torus n) : Vec n := (M:ℝ) • section0 n θ

lemma slope_meas (M : ℕ) (n : ℕ) : Measurable (slope (n := n) M) :=
  (measurable_const (a := (M:ℝ))).smul (section_preserves n).measurable

def tail (g : Torus (n+1)) : Torus n := fun i => g i.succ
abbrev Levels (a : ℝ) := {k : ℤ // a + (k:ℝ) ≠ 0}

def shift (M : ℕ) (t : ℝ) (z : Torus n) (θ : Torus n) :=
  project n (t • slope M θ) + z

lemma uniform {M : ℕ} (hM : 0 < M) {g : Torus (n+1)} (hg : M • g = 0)
    (k : Levels (rep (g 0))) (z : Torus n) :
    MeasurePreserving (shift M (rep (g 0) + k.val) z) := by
  let t := rep (g 0) + (k.val : ℝ)
  have ht : (t : UnitAddCircle) = g 0 := by
    have hk : ((k.val:ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨k.val,by rw [zsmul_eq_mul,mul_one]⟩
    unfold t; rw [AddCircle.coe_add,coe_rep,hk,add_zero]
  have hz : ((t * (M:ℝ) : ℝ) : UnitAddCircle) = 0 := by
    rw [mul_comm,← smul_eq_mul, Nat.cast_smul_eq_nsmul,AddCircle.coe_nsmul,ht]
    exact congrFun hg 0
  obtain ⟨j,ej⟩ := (AddCircle.coe_eq_zero_iff _).mp hz
  rw [zsmul_eq_mul,mul_one] at ej
  have hj : j ≠ 0 := by
    intro h
    exact mul_ne_zero k.property (Nat.cast_ne_zero.mpr hM.ne') (by simpa [h] using ej.symm)
  have e : shift M t z = fun θ => j • θ + z := by
    ext θ : 1
    rw [shift,slope,smul_smul,← ej,Int.cast_smul_eq_zsmul,map_zsmul,project_section]
  change MeasurePreserving (shift M t z)
  rw [e]
  exact (measurePreserving_add_right volume z).comp
    (Measure.measurePreserving_zsmul (volume : Measure (Torus n)) hj)

def base (x : Vec (n+1)) (D : ℝ) (g : Torus (n+1)) := (coords n x).1 + rep (g 0)*D

def hit (R D : ℝ) (M : ℕ) (x : Vec (n+1)) (g : Torus (n+1))
    (k : Levels (rep (g 0))) : Set (Torus n) :=
  shift M (rep (g 0)+k.val) (project n (coords n x).2 + tail g) ⁻¹'
    (project n '' slice n R (base x D g + k.val*D))

def bad (R D : ℝ) (M : ℕ) (x : Vec (n+1)) (g : Torus (n+1)) := ⋃ k, hit R D M x g k

variable {M : ℕ} {g : Torus (n+1)}

lemma bad_meas (hM : 0 < M) (hg : M • g = 0) (R D : ℝ) (x : Vec (n+1)) :
    MeasurableSet (bad R D M x g) := by
  refine MeasurableSet.iUnion fun k => MeasurableSet.preimage ?_ (uniform hM hg k _).measurable
  simpa using chart_image (0 : Torus n) (slice_meas (R := R) (t := base x D g + k.val*D))

lemma hit_vol (hr : 2*R < 1) (hM : 0 < M) (hg : M • g = 0)
    (D : ℝ) (x : Vec (n+1)) (k : Levels (rep (g 0))) :
    volume (hit R D M x g k) = volume (slice n R (base x D g + k.val * D)) := by
  have hm : MeasurableSet (project n '' slice n R (base x D g + k.val*D)) := by
    simpa using chart_image (0 : Torus n) (slice_meas (R := R) (t := base x D g + k.val*D))
  refine ((uniform hM hg k _).measure_preimage hm.nullMeasurableSet).trans ?_
  simpa using (chart_volume (0 : Torus n) (slice_meas (R := R)
    (t := base x D g + k.val * D)) (slice_inj hr)).symm

lemma avoid (hD : 0 < D) {θ : Torus n} {x y : Vec (n+1)}
    (h : θ ∉ bad R D M x g) (hy : y ∈ disk _ R)
    (he : project _ (shear hD (slope M θ) y) = project _ (shear hD (slope M θ) x) + g) :
    (coords n y).1 = (coords n x).1 ∧
    project n (coords n y).2 = project n (coords n x).2 + tail g := by
  have h₁ : ((coords n (shear hD (slope M θ) y)).1 : UnitAddCircle) =
      ((coords n (shear hD (slope M θ) x)).1 : UnitAddCircle) + g 0 := congrFun he 0
  have h₂ : project n (coords n (shear hD (slope M θ) y)).2 =
      project n (coords n (shear hD (slope M θ) x)).2 + tail g :=
    funext fun i => congrFun he i.succ
  rw [shear_coords,shear_coords] at h₁ h₂
  dsimp only at h₁ h₂
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ) (x :=
    (coords n y).1/D - (coords n x).1/D - rep (g 0))).mp (by
      rw [AddCircle.coe_sub,AddCircle.coe_sub,h₁,coe_rep]; abel)
  rw [zsmul_eq_mul,mul_one] at hk
  have t : rep (g 0)+k = (coords n y).1/D - (coords n x).1/D := by linarith
  have hv : project n (coords n y).2 =
      project n ((rep (g 0)+(k:ℝ)) • slope M θ) + (project n (coords n x).2 + tail g) := by
    rw [t,sub_smul,map_sub]
    rw [map_sub,map_sub] at h₂
    rw [← sub_add_cancel (project n (coords n y).2) (project n (((coords n y).1/D) • slope M θ)),
      h₂]
    abel
  by_cases hk' : rep (g 0)+(k:ℝ) = 0
  · rw [hk',zero_smul,map_zero,zero_add] at hv
    rw [hk',eq_comm,sub_eq_zero,div_left_inj' hD.ne'] at t
    exact ⟨t,hv⟩
  · have ht : (coords n y).1 = base x D g + k*D := by unfold base; rw [hk]; field_simp; ring
    exact (h (mem_iUnion.mpr ⟨⟨k,hk'⟩,(coords n y).2,ht ▸ in_slice hy,hv⟩)).elim

lemma avoid_alone (hD : 0 < D) (hr : 2*R < 1) {θ : Torus n} {x : Vec (n+1)}
    (hx : x ∈ disk _ R) (h : θ ∉ bad R D M x 0) : Alone R hD (slope M θ) x := by
  intro y hy he
  obtain ⟨l,u⟩ := avoid hD h hy (he.trans (add_zero _).symm)
  rw [show tail (0 : Torus (n+1)) = 0 from rfl,add_zero] at u
  exact (coords n).injective (Prod.ext l (slice_inj hr (l ▸ in_slice hy) (in_slice hx) u))

lemma avoid_small (hD : 0 < D) (hM : 0 < M) (hg : M • g = 0) (hr : (M:ℝ)*R < 1)
    {θ : Torus n} (h : θ ∉ bad R D M 0 g) {y : Vec (n+1)} (hy : y ∈ disk _ R)
    (he : project _ (shear hD (slope M θ) y) = g) : y = 0 := by
  have h0 : shear hD (slope M θ) 0 = 0 := (linear hD (slope M θ)).map_zero
  have a := (avoid hD h hy (by rw [he,h0,map_zero,zero_add])).1
  have f : shear hD (slope M θ) y = y := by
    apply (coords n).injective
    have t : (coords n y).1 = 0 := a
    rw [shear_coords,t,zero_div,zero_smul,sub_zero]
    exact Prod.ext t.symm rfl
  rw [f] at he
  have l : project _ (M • y) = 0 := by rw [map_nsmul,he,hg]
  have b : rad (M • y) < 1 := by
    rw [rad_nsmul]
    exact (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg M)).trans_lt hr
  have : M • y = 0 :=
    funext fun i => short_zero (congrFun l i) ((le_rad _ i).trans_lt b)
  exact (smul_eq_zero.mp this).resolve_left hM.ne'

end Corners.Lattice
