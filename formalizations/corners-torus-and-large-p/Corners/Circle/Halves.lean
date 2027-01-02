module

public import Corners.Trim

/-! # In dimension one a lifting set misses at least one quarter -/

@[expose] public section
noncomputable section
namespace Corners.Halves
open Set MeasureTheory

def half : UnitAddCircle := ((1/2:ℝ) : UnitAddCircle)

lemma turn (x : UnitAddCircle) :
    rep (x + half) = if rep x < 1/2 then rep x+1/2 else rep x-1/2 := by
  obtain ⟨a,b⟩ := rep_range x
  split_ifs with h
  · have e := rep_coe (x := rep x+1/2) ⟨by linarith,by linarith⟩
    rwa [AddCircle.coe_add,coe_rep] at e
  · have e := rep_coe (x := rep x+1/2-1) ⟨by linarith,by linarith⟩
    have k : ((1:ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨1,by simp⟩
    rw [AddCircle.coe_sub,AddCircle.coe_add,coe_rep,k,sub_zero,show rep x+1/2-1 = rep x-1/2 by ring] at e
    exact e

def lo (q : ℕ) := box q 1 (1/2)
lemma lo_mem {q : ℕ} {x : Torus 1} : x ∈ lo q ↔ rep (q • x 0) < 1/2 := by
  constructor
  · exact fun h => (h 0 (mem_univ _)).2
  · intro h i _
    rw [Fin.fin_one_eq_zero i]
    exact ⟨(rep_range _).1,h⟩

theorem upper {S : Block 1} (hm : MeasurableSet S) (hs : CornersLift S) :
    volume.real S ≤ 3/4 := by
  obtain ⟨q,hq,h⟩ := hs
  let u : Torus 1 := fun _ => ((1/2/(q:ℝ) : ℝ) : UnitAddCircle)
  have he : q • u 0 = half := by
    unfold u half
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
  have hu (x : Torus 1) : rep (q • (x+u) 0) =
      if rep (q • x 0) < 1/2 then rep (q • x 0)+1/2 else rep (q • x 0)-1/2 := by
    rw [Pi.add_apply,smul_add,he,turn]
  let A := lo q
  let B := A ×ˢ Aᶜ
  let X := Sᶜ ∩ B
  let Y := Sᶜ ∩ (Aᶜ ×ˢ Aᶜ)
  let Z := Sᶜ ∩ (A ×ˢ A)
  have k : B ⊆ X ∪ ((· + (u,0)) ⁻¹' Y ∪ (· + (0,u)) ⁻¹' Z) := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have x' := lo_mem.mp hx
    have y' := mt lo_mem.mpr hy
    have l : rep (q • (x+u) 0) = rep (q • x 0) + 1/2 := by rw [hu,ite_eq_left x']
    have r : rep (q • (y+u) 0) = rep (q • y 0) - 1/2 := by rw [hu,ite_eq_right y']
    by_cases a : (x,y) ∈ S
    · right
      by_cases b : (x+u,y) ∈ S
      · have c : (x,y+u) ∉ S := fun c => by linarith [h x y u a b c 0]
        right
        rw [mem_preimage,Prod.mk_add_mk,add_zero]
        exact ⟨c,hx,lo_mem.mpr (by linarith [(rep_range (q • y 0)).2])⟩
      · left
        rw [mem_preimage,Prod.mk_add_mk,add_zero]
        exact ⟨b,mt lo_mem.mp (by linarith [(rep_range (q • x 0)).1]),hy⟩
    · exact Or.inl ⟨a,hx,hy⟩
  have ma : MeasurableSet A := box_measurable _ _ _
  have my : MeasurableSet Y := hm.compl.inter (ma.compl.prod ma.compl)
  have mz : MeasurableSet Z := hm.compl.inter (ma.prod ma)
  have h1 := (measureReal_mono (μ := volume) k).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [(measurePreserving_add_right volume _).measureReal_preimage my.nullMeasurableSet,
    (measurePreserving_add_right volume _).measureReal_preimage mz.nullMeasurableSet] at h1
  have e : volume.real A = 1/2 := by
    rw [show A = box q 1 (1/2) from rfl,box_volume hq _ (by constructor <;> norm_num),pow_one]
  have v : volume.real B = 1/4 := by
    rw [show B = A ×ˢ Aᶜ from rfl,Measure.volume_eq_prod,measureReal_prod_prod,measureReal_compl ma,probReal_univ,e]
    norm_num
  have d : Disjoint X (Y ∪ Z) :=
    disjoint_left.mpr fun _ s z => z.elim (fun t => t.2.1 s.2.1) (fun t => s.2.2 t.2.2)
  have l : Disjoint Y Z := disjoint_left.mpr fun _ s t => s.2.1 t.2.1
  have m := measureReal_mono (μ := volume) (show X ∪ (Y ∪ Z) ⊆ Sᶜ from
    union_subset inter_subset_left (union_subset inter_subset_left inter_subset_left))
  rw [measureReal_union d (my.union mz),measureReal_union l mz,measureReal_compl hm,probReal_univ] at m
  linarith

end Corners.Halves
