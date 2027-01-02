module

public import Corners.Definitions
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Tensor powers and small steps

The circle identities and the measurable slicing lemma are adapted from
Shannon.Lift, Shannon.Tensor and Shannon.Shell in the companion 3-AP project (Apache-2.0).
-/

@[expose] public section
noncomputable section
namespace Corners
open MeasureTheory Set Finset

instance torusProbability (ι : Type) [Fintype ι] :
    IsProbabilityMeasure (volume : Measure (ι → UnitAddCircle)) where
  measure_univ := by rw [volume_pi, Measure.pi_univ]; simp

@[fun_prop] lemma measurable_rep : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

lemma rep_range (x) : rep x ∈ Ico (0:ℝ) 1 := by
  simpa only [rep, zero_add] using (AddCircle.equivIco 1 0 x).property

@[simp] lemma coe_rep (x) : ((rep x : ℝ) : UnitAddCircle) = x := AddCircle.coe_equivIco

lemma rep_coe {x : ℝ} (h : x ∈ Ico (0:ℝ) 1) : rep (x : UnitAddCircle) = x := by
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0) (by
    simpa only [zero_add] using (rep_range (x : UnitAddCircle))) (by simpa using h)).mp
  rw [coe_rep]

lemma norm_coe_le (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  have h := AddCircle.norm_le_half_period (p := (1:ℝ)) (x := (x : UnitAddCircle)) (by norm_num)
  rcases le_total (|(1:ℝ)|/2) |x| with e|e
  · exact h.trans e
  · exact ((AddCircle.norm_coe_eq_abs_iff (x := x) (p := (1:ℝ)) (by norm_num)).mpr e).le

lemma nsmul_preserves {q : ℕ} (hq : 0 < q) :
    MeasurePreserving (fun x : UnitAddCircle => q • x) := by
  simpa only [natCast_zsmul] using Measure.measurePreserving_zsmul
    (volume : Measure UnitAddCircle) (show (q:ℤ) ≠ 0 by omega)

lemma short_rep {η : ℝ} {u : UnitAddCircle} (h : ‖u‖ < η) :
    ∃ r : ℝ, (r : UnitAddCircle) = u ∧ |r| < η := by
  have he := UnitAddCircle.norm_eq (x := rep u)
  rw [coe_rep] at he
  refine ⟨_,?_,he.symm.trans_lt h⟩
  have hz : (((round (rep u) : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨round (rep u), by rw [zsmul_eq_mul,mul_one]⟩
  rw [AddCircle.coe_sub,coe_rep,hz,sub_zero]

lemma slab {α : Type} [MeasureSpace α] [IsFiniteMeasure (volume : Measure α)]
    {E : Set α} (hE : MeasurableSet E) {f : α → ℝ} (hf : Measurable f)
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) (hb : ∀ x ∈ E, f x ∈ Set.Icc 0 B) :
    ∃ K ⊆ E, MeasurableSet K ∧ volume.real E ≤ (1+B/η) * volume.real K ∧
      ∀ x ∈ K, ∀ y ∈ K, f x - f y < η := by
  let n := ⌊B/η⌋₊ + 1
  let parts (i : Fin n) := E ∩ f ⁻¹' Set.Ico (i.val*η) ((i.val+1)*η)
  have hc : E ⊆ ⋃ i, parts i := by
    intro x hx
    have hi : ⌊f x/η⌋₊ < n := Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (hb x hx).2 hη.le))
    exact Set.mem_iUnion.mpr ⟨⟨_,hi⟩,hx,(le_div_iff₀ hη).mp
      (Nat.floor_le (div_nonneg (hb x hx).1 hη.le)),(div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)⟩
  obtain ⟨i,_,hi⟩ := exists_max_image Finset.univ (fun i => volume.real (parts i)) univ_nonempty
  refine ⟨parts i,Set.inter_subset_left,hE.inter (measurableSet_Ico.preimage hf),?_,?_⟩
  · apply (measureReal_mono hc).trans
    apply (measureReal_iUnion_fintype_le parts).trans
    apply (sum_le_sum hi).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    unfold n
    push_cast
    linarith [Nat.floor_le (div_nonneg hB hη.le)]
  · rintro x ⟨_,_,hx⟩ y ⟨_,hy,_⟩
    linarith

variable {k d q : ℕ} {S : Block d} {η B : ℝ}

def group (k d : ℕ) : Torus (k*d) × Torus (k*d) →+ (Fin k → Torus d × Torus d) where
  toFun z i := (fun j => z.1 (finProdFinEquiv (i,j)), fun j => z.2 (finProdFinEquiv (i,j)))
  map_zero' := rfl
  map_add' _ _ := rfl

instance haarProd (a b : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (Torus a × Torus b)) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Torus a)) (volume : Measure (Torus b))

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

lemma group_preserves (k d : ℕ) : MeasurePreserving (group k d) :=
  ((volume_measurePreserving_arrowProdEquivProdArrow (Torus d) (Torus d) (Fin k)).symm _).comp
    ((groupT_preserves k d).prod (groupT_preserves k d))

def tensor (k : ℕ) (S : Block d) : Block (k*d) :=
  group k d ⁻¹' (Set.univ.pi fun _ => S)

lemma mem_tensor {z : Torus (k*d) × Torus (k*d)} :
    z ∈ tensor k S ↔ ∀ i, group k d z i ∈ S := by simp [tensor, Set.mem_pi]

lemma tensor_measurable (k : ℕ) (hS : MeasurableSet S) : MeasurableSet (tensor k S) :=
  (MeasurableSet.univ_pi fun _ => hS).preimage (group_preserves k d).measurable

lemma tensor_volume (k : ℕ) (hS : MeasurableSet S) :
    volume.real (tensor k S) = volume.real S ^ k := by
  rw [tensor, (group_preserves k d).measureReal_preimage
    (MeasurableSet.univ_pi fun _ => hS).nullMeasurableSet,
    measureReal_def, volume_pi, Measure.pi_pi]
  simp [measureReal_def]

/-- A height function with a definite second difference along each corner. -/
def Height (q : ℕ) (B : ℝ) (S : Block d) : Prop :=
  ∃ H : Torus d × Torus d → ℝ, Measurable H ∧ (∀ z ∈ S, H z ∈ Set.Icc 0 B) ∧
    ∀ x y h, (x,y) ∈ S → (x+h,y) ∈ S → (x,y+h) ∈ S →
      2 * ‖q • h‖ ^ 2 ≤ H (x+h,y) + H (x,y+h) - 2 * H (x,y)

def Small (q : ℕ) (η : ℝ) (S : Block d) : Prop :=
  ∀ x y h, (x,y) ∈ S → (x+h,y) ∈ S → (x,y+h) ∈ S → ‖q • h‖ < η

lemma Height.shell (h : Height q B S) (hS : MeasurableSet S) (hb : 0 ≤ B) (hη : 0 < η) :
    ∃ K ⊆ S, MeasurableSet K ∧ volume.real S ≤ (1+B/η^2) * volume.real K ∧ Small q η K := by
  obtain ⟨H,hm,hr,he⟩ := h
  obtain ⟨K,hK,hM,hv,hf⟩ := slab hS hm hb (pow_pos hη 2) hr
  refine ⟨K,hK,hM,hv,?_⟩
  intro x y t h₁ h₂ h₃
  have ht : ‖q • t‖ ^ 2 < η ^ 2 := by
    linarith [he x y t (hK h₁) (hK h₂) (hK h₃), hf _ h₂ _ h₁, hf _ h₃ _ h₁]
  simpa [abs_of_pos hη] using sq_lt_sq.mp ht

lemma Height.tensor (h : Height q B S) (k : ℕ) :
    Height q (k*B) (Corners.tensor k S) := by
  obtain ⟨H,hm,hr,he⟩ := h
  let f := group k d
  have hf := (group_preserves k d).measurable
  refine ⟨fun z => ∑ i, H (f z i),
    Finset.measurable_fun_sum _ (fun i _ => hm.comp ((measurable_pi_apply i).comp hf)), ?_, ?_⟩
  · intro z hz
    have hb (i) := hr _ (mem_tensor.mp hz i)
    exact ⟨sum_nonneg (fun i _ => (hb i).1),
      (sum_le_sum (g := fun _ => B) fun i _ => (hb i).2).trans (by simp)⟩
  intro x y t h₁ h₂ h₃
  let b (i : Fin k) := H (f (x+t,y) i) + H (f (x,y+t) i) - 2 * H (f (x,y) i)
  let u (i : Fin k) : Torus d := fun j => t (finProdFinEquiv (i,j))
  have hb (i : Fin k) : 2 * ‖q • u i‖ ^ 2 ≤ b i :=
    he (f (x,y) i).1 (f (x,y) i).2 (u i)
      (mem_tensor.mp h₁ i) (mem_tensor.mp h₂ i) (mem_tensor.mp h₃ i)
  have hpos (i) (_ : i ∈ Finset.univ) : 0 ≤ b i := le_trans (by positivity) (hb i)
  have hp := sum_nonneg hpos
  rw [← sum_add_distrib, Finset.mul_sum, ← sum_sub_distrib]
  change 2 * ‖q • t‖ ^ 2 ≤ ∑ i, b i
  have hh : ‖q • t‖ ≤ Real.sqrt ((∑ i, b i) / 2) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    obtain ⟨⟨a,c⟩,rfl⟩ := finProdFinEquiv.surjective j
    refine (norm_le_pi_norm (q • u a) c).trans (Real.le_sqrt_of_sq_le ?_)
    linarith [hb a, single_le_sum hpos (mem_univ a)]
  linarith [(Real.le_sqrt (norm_nonneg _) (by positivity)).mp hh]

end Corners
