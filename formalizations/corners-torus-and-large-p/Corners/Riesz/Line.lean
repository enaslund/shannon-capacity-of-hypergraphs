module

public import Corners.Riesz.Basic

/-!
# One-dimensional rearrangement

Take a left tail of A and a right tail of B, both of length t. Over
a fixed sum, the pairs meeting either tail can be charged to just one
of them. The resulting bound (a-t)(b-t) + tc is exact for intervals.
-/

@[expose] public section
noncomputable section
namespace Corners.Riesz
open Set MeasureTheory

variable {A B C : Set ℝ} {R t : ℝ}

def low (A : Set ℝ) (z : ℝ) := A ∩ Iic z
def high (A : Set ℝ) (z : ℝ) := A \ Iic z

lemma lo (hA : Region A) (z : ℝ) : Region (low A z) := hA.inter measurableSet_Iic
lemma hi (hA : Region A) (z : ℝ) : Region (high A z) := hA.diff measurableSet_Iic
lemma split (hA : Region A) (z : ℝ) :
    volume.real (low A z) + volume.real (high A z) = volume.real A :=
  measureReal_inter_add_sdiff measurableSet_Iic hA.fin

lemma quantile (hA : Region A) (bA : A ⊆ Icc (-R) R) (hr : 0 ≤ R)
    (ht : 0 ≤ t) (ht' : t ≤ volume.real A) : ∃ z, volume.real (low A z) = t := by
  let f z := volume.real (low A z)
  have aux {x y : ℝ} (h : x ≤ y) : f y ≤ f x + (y-x) := by
    have sub : low A y ⊆ low A x ∪ Ioc x y := by
      rintro u ⟨hu,hy⟩
      rcases le_or_gt u x with hx|hx
      · exact Or.inl ⟨hu,hx⟩
      · exact Or.inr ⟨hx,hy⟩
    apply (measureReal_mono (μ := volume) sub (measure_union_lt_top (lo hA x).fin.lt_top
      (measure_Ioc_lt_top)).ne).trans
    apply (measureReal_union_le _ _).trans
    rw [Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr h)]
  have hf : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq,NNReal.coe_one, one_mul,abs_le]
    have m : Monotone f := fun _ y h => measureReal_mono
      (inter_subset_inter_right _ (Iic_subset_Iic.mpr h)) (lo hA y).fin
    rcases le_total x y with h|h
    · constructor <;> linarith [m h,aux h,le_abs_self (x-y),neg_le_abs (x-y)]
    · constructor <;> linarith [m h,aux h,le_abs_self (x-y),neg_le_abs (x-y)]
  have h0 : low A (-R-1) = ∅ := eq_empty_of_forall_notMem fun x hx =>
    (by have := (bA hx.1).1; have : x ≤ -R-1 := hx.2; linarith)
  have h1 : low A R = A := inter_eq_self_of_subset_left fun _ hx => (bA hx).2
  obtain ⟨x,_,e⟩ := intermediate_value_Icc (show -R-1 ≤ R by linarith) hf.continuous.continuousOn
    (show t ∈ Icc (f (-R-1)) (f R) by simp [f,h0,h1,ht,ht'])
  exact ⟨x,e⟩

def cover (A B C : Set ℝ) (z w : ℝ) :=
  high A z ×ˢ low B w ∪ (left (low A z) (low C (z+w)) ∪ right (high C (z+w)) (high B w))

lemma cover_sub (A B C : Set ℝ) (z w : ℝ) : sumsIn A B C ⊆ cover A B C z w := by
  rintro ⟨x,y⟩ ⟨hx,hy,hs⟩
  by_cases h : z < x ∧ y ≤ w
  · exact Or.inl ⟨⟨hx,not_le.mpr h.1⟩,hy,h.2⟩
  right
  rcases le_or_gt (x+y) (z+w) with he|he
  · exact Or.inl ⟨⟨hx,le_of_not_gt fun e => h ⟨e,by linarith⟩⟩,hs,he⟩
  · exact Or.inr ⟨⟨hs,not_le.mpr he⟩,hy,fun e => h ⟨by change y ≤ w at e; linarith,e⟩⟩

lemma cover_mass (hA : Region A) (hB : Region B) (hC : Region C)
    {z w : ℝ} (hz : volume.real (low A z) = t) (hw : volume.real (high B w) = t) :
    Region (cover A B C z w) ∧ volume.real (cover A B C z w) =
      (volume.real A-t)*(volume.real B-t)+t*volume.real C := by
  have m := (hi hA z).prod (lo hB w)
  have l := (lo hA z).left (lo hC (z+w))
  have r := (hi hC (z+w)).right (hi hB w)
  refine ⟨m.union (l.union r),?_⟩
  have d : Disjoint (high A z ×ˢ low B w)
      (left (low A z) (low C (z+w)) ∪ right (high C (z+w)) (high B w)) := by
    refine disjoint_left.mpr fun _ h e => ?_
    rcases e with e|e
    · exact h.1.2 e.1.2
    · exact e.2.2 h.2.2
  have e : Disjoint (left (low A z) (low C (z+w))) (right (high C (z+w)) (high B w)) :=
    disjoint_left.mpr fun _ h e => e.1.2 h.2.2
  rw [cover,measureReal_union d (l.union r).meas m.fin (l.union r).fin,
    measureReal_union e r.meas l.fin r.fin,mass_prod,mass_left (lo hA z) (lo hC (z+w)),
    mass_right (hi hC (z+w)) (hi hB w),← split hA z,← split hB w,← split hC (z+w),hz,hw]
  ring

def segment (a : ℝ) := Ioc (-a/2) (a/2)

lemma segment_region (a : ℝ) : Region (segment a) :=
  ⟨measurableSet_Ioc,measure_Ioc_lt_top.ne⟩

lemma length_segment {a : ℝ} (ha : 0 ≤ a) : volume.real (segment a) = a := by
  rw [segment,Real.volume_real_Ioc,show a/2- -a/2 = a by ring,max_eq_left ha]

variable {a b c : ℝ}

lemma segment_low (ht : 0 ≤ t) (ha : t ≤ a) : volume.real (low (segment a) (-a/2+t)) = t := by
  have e : low (segment a) (-a/2+t) = Ioc (-a/2) (-a/2+t) := by
    ext x
    simp only [low,segment,mem_inter_iff,mem_Ioc,mem_Iic]
    constructor
    · rintro ⟨⟨h,_⟩,k⟩; exact ⟨h,k⟩
    · rintro ⟨h,k⟩; exact ⟨⟨h,by linarith⟩,k⟩
  rw [e,Real.volume_real_Ioc,add_sub_cancel_left,max_eq_left ht]

lemma segment_high (ht : 0 ≤ t) (hb : t ≤ b) : volume.real (high (segment b) (b/2-t)) = t := by
  have h := split (segment_region b) (b/2-t)
  rw [length_segment (ht.trans hb),show b/2-t = -b/2+(b-t) by ring,
    segment_low (by linarith) (by linarith),show -b/2+(b-t) = b/2-t by ring] at h
  linarith

/-- The three pieces of the cover are all used at the optimal cut. -/
lemma tight
    (hs : 0 < t → 2*t ≤ a+b-c) (hl : t < a → t < b → a+b-c ≤ 2*t) :
    cover (segment a) (segment b) (segment c) (-a/2+t) (b/2-t) ⊆
      sumsIn (segment a) (segment b) (segment c) := by
  rintro ⟨x,y⟩
  simp only [cover,mem_union,mem_prod,high,low,segment,mem_sdiff,mem_inter_iff,
    mem_Ioc,mem_Iic,not_le,left,right,mem_preimage,sumsIn,mem_ofPred_eq]
  rintro (⟨⟨hx,h⟩,⟨hy,k⟩⟩ | ⟨⟨hx,h⟩,⟨hz,k⟩⟩ | ⟨⟨hz,h⟩,⟨hy,k⟩⟩)
  · have := hl (by linarith [hx.2]) (by linarith [hy.1])
    exact ⟨hx,hy,by linarith [hy.1],by linarith [hx.2]⟩
  · have := hs (by linarith [hx.1])
    exact ⟨hx,⟨by linarith [hz.1],by linarith [hx.1]⟩,hz⟩
  · have := hs (by linarith [hy.2])
    exact ⟨⟨by linarith [hy.2],by linarith [hz.2]⟩,hy,hz⟩

lemma cut_bound (hA : Region A) (hB : Region B) (hC : Region C)
    (bA : A ⊆ Icc (-R) R) (bB : B ⊆ Icc (-R) R) (hr : 0 ≤ R)
    (ht : 0 ≤ t) (ha : t ≤ volume.real A) (hb : t ≤ volume.real B) :
    volume.real (sumsIn A B C) ≤ (volume.real A-t)*(volume.real B-t)+t*volume.real C := by
  obtain ⟨z,hz⟩ := quantile hA bA hr ht ha
  obtain ⟨w,hw⟩ := quantile hB bB hr (sub_nonneg.mpr hb) (sub_le_self _ ht)
  obtain ⟨f,e⟩ := cover_mass hA hB hC hz (w := w) (by linarith [split hB w])
  exact (measureReal_mono (cover_sub _ _ _ z w) f.fin).trans e.le

theorem line (hA : Region A) (hB : Region B) (hC : Region C)
    (bA : A ⊆ Icc (-R) R) (bB : B ⊆ Icc (-R) R) (hr : 0 ≤ R) :
    volume (sumsIn A B C) ≤ volume (sumsIn (segment (volume.real A))
      (segment (volume.real B)) (segment (volume.real C))) := by
  let a := volume.real A
  let b := volume.real B
  let c := volume.real C
  let t := min (min a b) (max 0 ((a+b-c)/2))
  have ap : 0 ≤ a := measureReal_nonneg
  have bp : 0 ≤ b := measureReal_nonneg
  have cp : 0 ≤ c := measureReal_nonneg
  have ht : 0 ≤ t := le_min (le_min ap bp) (le_max_left _ _)
  have ha : t ≤ a := min_le_of_left_le (min_le_left _ _)
  have hb : t ≤ b := min_le_of_left_le (min_le_right _ _)
  have hs : 0 < t → 2*t ≤ a+b-c := by
    intro h
    have e : t ≤ max 0 ((a+b-c)/2) := min_le_right _ _
    rcases le_max_iff.mp e with he|he <;> linarith
  have hl : t < a → t < b → a+b-c ≤ 2*t := by
    intro h k
    rcases min_choice (min a b) (max 0 ((a+b-c)/2)) with e|e
    · exact ((lt_min h k).ne e).elim
    · change t = _ at e
      linarith [le_max_right (0:ℝ) ((a+b-c)/2)]
  apply (ENNReal.toReal_le_toReal (hA.tri hB hC.meas).fin
    ((segment_region a).tri (segment_region b) (segment_region c).meas).fin).mp
  apply (cut_bound hA hB hC bA bB hr ht ha hb).trans
  refine le_trans ?_ (measureReal_mono (tight hs hl)
    ((segment_region a).tri (segment_region b) (segment_region c).meas).fin)
  rw [(cover_mass (segment_region a) (segment_region b) (segment_region c)
    (segment_low ht ha) (segment_high ht hb)).2,length_segment ap,length_segment bp,length_segment cp]

end Corners.Riesz
