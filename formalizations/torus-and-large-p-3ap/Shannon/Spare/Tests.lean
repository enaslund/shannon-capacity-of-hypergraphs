module

public import Shannon.Spare.Pair

@[expose] public section

/-!
# Exclusion of negative second differences across a pair of arcs
-/

namespace Shannon.Probe.Mask.Stripe
open Set MeasureTheory Alphabet Row
noncomputable section

variable [regime : Policy] {V : Prices} (D : Extension) (P : Probe V)

def pieces : Fin 4 → Set (UnitAddCircle × P.base) :=
  ![free D ×ˢ P.base.support, (first D).keep P, (second D).keep P, center D P]

lemma pieces_meas (i) : MeasurableSet (pieces D P i) := by
  fin_cases i
  · exact (free_open D).measurableSet.prod P.base.measurable
  · exact (first D).measurable P
  · exact (second D).measurable P
  exact center_meas D P

structure Place (i : Fin 4) (j : ℝ) (x : UnitAddCircle × P.base) : Prop where
  index : j=0 ∨ j=1
  bounds : read x.1 ∈ Ioo (D.left j) (D.U+D.e)
  row : read x.1 ∈ kind D i
  aux : x.2 ∈ P.base.support
  low : read x.1 < D.left j+2*D.e → ((read x.1-D.left j)/D.e,x.2) ∈ P.sets false
  high : D.U < read x.1 → ((read x.1-D.U)/D.e,x.2) ∈ P.sets true

variable {D P} (hl : 2*D.e ≤ D.l)
include hl

lemma entry {x} {i} (h : x ∈ pieces D P i) :
    ∃ j, Place D P i j x ∧ angle (read x.1/2+j) = x.1 := by
  have h₁ := limit D
  have he := D.he
  fin_cases i
  · change x ∈ free D ×ˢ P.base.support at h
    have hw : x.1 ∈ strip (D.l+2*D.e) D.U 0 ∪ strip (2*D.e) D.l 1 ∪
        strip (D.l+2*D.e) D.U 1 := by
      simpa only [free,strip,add_div,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
        add_zero] using h.1
    have hu : D.U ≤ 2 := by linarith [D.length]
    rcases hw with (a|a)|a
    · obtain ⟨⟨u,v⟩,e⟩ := at_strip (by linarith [D.hl]) hu (.inl rfl) a
      refine ⟨0,⟨.inl rfl,?_,.inr ⟨u,v⟩,h.2,?_,?_⟩,e⟩
      · simp only [Extension.left,mem_Ioo]; constructor <;> linarith
      · unfold Extension.left; intro; linarith
      intro; linarith
    · obtain ⟨⟨u,v⟩,e⟩ := at_strip (by linarith) (by linarith) (.inr rfl) a
      refine ⟨1,⟨.inr rfl,?_,.inl ⟨u,v⟩,h.2,?_,?_⟩,e⟩
      · simp only [Extension.left,mem_Ioo]; constructor <;> linarith
      · unfold Extension.left; intro; linarith
      intro; linarith
    obtain ⟨⟨u,v⟩,e⟩ := at_strip (by linarith [D.hl]) hu (.inr rfl) a
    refine ⟨1,⟨.inr rfl,?_,.inr ⟨u,v⟩,h.2,?_,?_⟩,e⟩
    · simp only [Extension.left,mem_Ioo]; constructor <;> linarith
    · unfold Extension.left; intro; linarith
    intro; linarith
  · change x ∈ (first D).keep P at h
    obtain ⟨⟨a,b⟩,c⟩ := at_strip (l := 0) (u := 0+2*D.e)
      le_rfl (by linarith [width D]) (.inr rfl) h.1
    refine ⟨1,⟨.inr rfl,?_,?_,h.2.1,?_,?_⟩,c⟩
    · simp only [Extension.left,mem_Ioo]; constructor <;> linarith
    · exact ⟨a,by linarith⟩
    · intro _
      rw [Extension.left,sub_self,mul_zero]
      exact h.2.2.resolve_left (by simp [first])
    intro; linarith
  · change x ∈ (second D).keep P at h
    rcases show x.1 ∈ strip D.l (D.l+2*D.e) 0 ∪ strip D.l (D.l+2*D.e) 1 from h.1 with hx|hx
    · obtain ⟨a,c⟩ := at_strip D.hl (cap D) (.inl rfl) hx
      refine ⟨0,⟨.inl rfl,?_,a,h.2.1,?_,?_⟩,c⟩
      · simp only [Extension.left,mem_Ioo]; constructor <;> linarith [a.1,a.2]
      · intro _
        rw [Extension.left,sub_zero,mul_one]
        exact h.2.2.resolve_left (by simp [strict D hx])
      intro; linarith [a.2]
    obtain ⟨a,c⟩ := at_strip D.hl (cap D) (.inr rfl) hx
    refine ⟨1,⟨.inr rfl,?_,a,h.2.1,?_,?_⟩,c⟩
    · simp only [Extension.left,mem_Ioo]; constructor <;> linarith [a.1,a.2]
    · unfold Extension.left; intro; linarith [a.1]
    intro; linarith [a.2]
  change x ∈ center D P at h
  have hw (j : ℝ) (hj : j=0 ∨ j=1) : Place D P 3 j x := by
    have h₂ := (D.widths hj).2
    exact ⟨hj,⟨by linarith [h.1.1],h.1.2⟩,h.1,P.sub _ _ h.2,
      fun _ => by linarith [h.1.1],fun _ => h.2⟩
  have ha : 0 ≤ D.U := by unfold Extension.U; linarith
  rcases find h.1 ha D.length.le with a|a
  · exact ⟨0,hw _ (.inl rfl),(at_strip ha D.length.le (.inl rfl) a).2⟩
  exact ⟨1,hw _ (.inr rfl),(at_strip ha D.length.le (.inr rfl) a).2⟩

lemma sub : (⋃ i, pieces D P i) ⊆ arcs D.l (D.U+D.e) (D.U+D.e) ×ˢ P.base.support := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,a,ha⟩ := entry hl hi
  refine ⟨?_,a.aux⟩
  obtain ⟨h₁,h₂⟩ := a.bounds
  rcases a.index with rfl|rfl <;> unfold Extension.left at h₁
  · exact .inl ⟨_,⟨by linarith,by linarith⟩,ha⟩
  exact .inr ⟨_,⟨by linarith,by linarith⟩,ha⟩

lemma convex (x y z) (h : inside (⋃ i, pieces D P i) x y z) :
    2*read y.1 ≤ read x.1+read z.1 := by
  obtain ⟨i,hx⟩ := mem_iUnion.mp h.1
  obtain ⟨j,hy⟩ := mem_iUnion.mp h.2.1
  obtain ⟨k,hz⟩ := mem_iUnion.mp h.2.2.1
  obtain ⟨a,ha,ea⟩ := entry hl hx
  obtain ⟨b,hb,eb⟩ := entry hl hy
  obtain ⟨c,hc,ec⟩ := entry hl hz
  by_contra! hh
  obtain ⟨he,hk⟩ := Law.indices ha.index hc.index hb.index
    ((D.widths ha.index).1.trans_lt ha.bounds.1)
    ((D.widths hc.index).1.trans_lt hc.bounds.1) (hb.bounds.2.trans D.length)
    hh (by rw [map_add,ea,ec,map_add,eb]; exact congrArg Prod.fst h.2.2.2)
  unfold twice at he
  have ht : D.left a + D.left c = 2*D.U-2 := by
    rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Extension.left Extension.U <;> ring
  have h₁ := ha.bounds.1
  have h₂ := hb.bounds.2
  have h₃ := hc.bounds.1
  apply P.mixed _ (ha.low (by linarith)) (hb.high (by linarith)) (hc.low (by linarith))
    (congrArg Prod.snd h.2.2.2)
  apply le_of_eq
  linear_combination (1/D.e)*he - (1/D.e)*ht

lemma free_separates (V : Prices) : Separates 2 (free D) := by
  have ht (x : UnitAddCircle) (h : x ∈ free D) :
      (x,angle (1/2)) ∈ pieces D (terminal V) 0 := by
    refine ⟨h,?_⟩
    change angle (1/2) ∈ (interval 0).support
    rw [interval_support]
    exact ⟨1/2,by norm_num,rfl⟩
  apply (Staged.measure read read_meas (R := inside (free D)) ?_).mono
  · exact fun _ _ _ h => read_eq h.2.1
  exact fun x y z h => convex (P := terminal V) hl (x,angle (1/2)) (y,angle (1/2)) (z,angle (1/2))
    ⟨mem_iUnion.mpr ⟨0,ht _ h.1⟩,mem_iUnion.mpr ⟨0,ht _ h.2.1⟩,
      mem_iUnion.mpr ⟨0,ht _ h.2.2.1⟩,Prod.ext h.2.2.2 rfl⟩

end
end Shannon.Probe.Mask.Stripe
