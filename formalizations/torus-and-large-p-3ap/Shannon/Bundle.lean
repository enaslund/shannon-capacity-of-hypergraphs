module

public import Shannon.Fold

@[expose] public section

/-!
# Moving unrevealed information past a measurement

A box in front of the remaining coordinates can store which lifts
were taken. No measurement on this box is needed until the choice
of lift has ceased to affect the rest of the construction.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory Filter Topology Alphabet

variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [CompactSpace X]

namespace Box
lemma Rearrange.peel (B C D : Box) : Rearrange (B ⊠ᵇ C ⊠ᵇ D) (C ⊠ᵇ B ⊠ᵇ D)
    (fun x => (x.2.1,x.1,x.2.2)) :=
  (Rearrange.assoc C B D).comp (((Rearrange.swap B C).prod (Rearrange.id D)).comp
    (Rearrange.left B C D))

end Box

namespace Budget
variable (T : Budget X) (B : Box) [regime : Policy] (V : Prices)

lemma affine_snd [IsTopologicalAddGroup X] {a : ℤ} {w : ℕ} (ha : |a| = (2:ℤ)^w)
    (t : X) {E : Set (B × X)} (he : IsOpen E) :
    (add B T).gain V E ≤ (add B T).gain V ((fun x => (x.1,a • x.2+t)) ⁻¹' E) := by
  have ho := he.preimage (show Continuous fun x : B × X => (x.1,a • x.2+t) by fun_prop)
  apply le_of_tendsto_of_tendsto ((add B T).limit V he) ((add B T).limit V ho)
  refine Eventually.of_forall fun n => ?_
  let C := T.block n
  let g : C →+ C := a • AddMonoidHom.id C.A.Space
  let f : B × C →+ B × C := (AddMonoidHom.id B.A.Space).prodMap g
  have hg : MeasurePreserving g := Measure.measurePreserving_zsmul volume
    (show a ≠ 0 from abs_pos.mp (ha.symm ▸ (by positivity : (0:ℤ) < 2^w)))
  have hf : MeasurePreserving f := (MeasurePreserving.id _).prod hg
  have hw (x y) (h : f x = f y) : (2^w : ℕ) • x = (2^w : ℕ) • y := by
    refine Prod.ext (congrArg ((2^w : ℕ) • ·) (congrArg Prod.fst h)) ?_
    have h' : a • x.2 = a • y.2 := congrArg Prod.snd h
    change (2^w : ℕ) • x.2 = (2^w : ℕ) • y.2
    rw [← natCast_zsmul,← natCast_zsmul]
    push_cast
    rw [← ha]
    rcases abs_choice a with e|e
    · rwa [e]
    rw [e,neg_smul,neg_smul,h']
  have hk := ((add B T).inner_open he n).measurableSet
  have hx := V.pay_affine hk f hf hw (0,T.proj n t)
  refine div_le_div_of_nonneg_right (hx.trans (V.pay_mono
    (hk.preimage (hf.measurable.add_const _)) ((add B T).inner_open ho n).measurableSet ?_))
      ((B ⊠ᵇ C).pos V).le
  rintro _ h x rfl
  exact h _ (Prod.ext (add_zero _).symm (by
    change T.proj n (a • x.2+t) = a • T.proj n x.2 + T.proj n t
    rw [map_add,map_zsmul]))

lemma both_affine [IsTopologicalAddGroup X] {a : ℤ} {w : ℕ} (ha : |a| = (2:ℤ)^w)
    (t : X) {E F : Set X} (he : IsOpen E) (hf : IsOpen F) :
    T.both V E F ≤ T.both V ((fun x => a • x+t) ⁻¹' E) ((fun x => a • x+t) ⁻¹' F) :=
  mul_le_mul_of_nonneg_left (T.affine_snd Box.letter V ha t (twins_open he hf 0 (1/2)))
    (mul_nonneg (by norm_num) (Box.letter.pos V).le)

end Budget

def tab (l : ℝ) := band l (l+1/2)
def tabs := tab 0 ∪ tab 1

lemma tab_open (l) : IsOpen (tab l) := band_open _ _
lemma tabs_open : IsOpen tabs := (tab_open _).union (tab_open _)
lemma tab_volume (l) : volume.real (tab l) = 1/4 := by
  unfold tab
  rw [band_volume (by linarith),add_sub_cancel_left,max_eq_right (by norm_num)]
  norm_num

lemma tab_disjoint : Disjoint (tab 0) (tab 1) := by
  simpa only [tab,zero_add] using antipodal (l := 0) (w := 1/2) (by norm_num)

lemma tabs_volume : volume.real tabs = 1/2 := by
  rw [tabs,measureReal_union tab_disjoint (tab_open _).measurableSet,tab_volume,tab_volume]
  norm_num

lemma tabs_double {x} (h : x ∈ tabs) : (2:ℕ) • x ∈ band 0 1 := by
  rcases h with ⟨r,⟨a,b⟩,rfl⟩|⟨r,⟨a,b⟩,rfl⟩
  · exact ⟨r+r,⟨by linarith,by linarith⟩,by rw [map_add,two_smul]⟩
  · exact ⟨r+r-2,⟨by linarith,by linarith⟩,by rw [map_sub,angle_two,sub_zero,map_add,two_smul]⟩

lemma tabs_separate : Separates 2 tabs := by
  let f (x : UnitAddCircle) := rep 0 ((2:ℕ) • x)
  have h (x y z : UnitAddCircle) (he : inside tabs x y z) :
      2*f y ≤ f x + f z ∧ (f x=f y → (2:ℕ) • x=(2:ℕ) • y) := by
    obtain ⟨r,⟨hr,hr'⟩,hx⟩ := tabs_double he.1
    obtain ⟨s,⟨hs,hs'⟩,hy⟩ := tabs_double he.2.1
    obtain ⟨t,⟨ht,ht'⟩,hz⟩ := tabs_double he.2.2.1
    have e : angle (r+t) = angle (s+s) := by
      rw [map_add,map_add,hx,hy,hz,←smul_add,←smul_add,he.2.2.2]
    have h' := angle_inj (by linarith) (by linarith) e
    unfold f
    rw [←hx,←hy,←hz,rep_angle ⟨hr,by linarith⟩,rep_angle ⟨hs,by linarith⟩,
      rep_angle ⟨ht,by linarith⟩]
    exact ⟨by linarith,congrArg angle⟩
  exact (Staged.measure f (by unfold f; fun_prop) (R := inside tabs)
    (fun x y z e => (h x y z e).1)).mono fun x y z e => (h x y z e.1).2 e.2.1

variable [regime : Policy] (V : Prices)

lemma Prices.hidden {B : Box} {K E : Set B} (hs : Captures 2 K)
    (he : IsOpen E) (hk : E ⊆ K) : volume.real E ≤ V.pay B.A E := by
  have h : (B.A.cut E).Accepts 0 E := by
    refine ⟨he.measurableSet,?_,1,?_⟩
    · intro x hx
      rwa [cut_support he.measurableSet,multiplier_zero,one_smul]
    rw [multiplier_one]
    exact Tested.weaken hs fun _ _ _ a => ⟨hk a.1,hk a.2.1,hk a.2.2.1,a.2.2.2⟩
  exact h.le.trans (V.bounds _).1

namespace Budget
variable (T : Budget X)

lemma hidden {B : Box} {K D : Set B} {E : Set X} (hs : Captures 2 K)
    (hd : IsOpen D) (hk : D ⊆ K) (he : IsOpen E) :
    volume.real D * T.gain V E ≤ V.val B.A * (add B T).gain V (D ×ˢ E) := by
  rw [T.prepend _ _ hd he,Prices.share,←mul_assoc,mul_div_cancel₀ _ (B.pos V).ne']
  exact mul_le_mul_of_nonneg_right (V.hidden hs hd hk) (T.bounds V he).1

lemma both_same {E : Set X} (he : IsOpen E) : 2*T.gain V E ≤ T.both V E E := by
  have e : twins 0 (1/2) E E = tabs ×ˢ E := by
    simp only [twins,←union_prod,zero_add,tabs,tab]
  have h := T.hidden V (B := Box.letter) (Staged.tested tabs_separate)
    tabs_open Subset.rfl he
  rw [tabs_volume] at h
  rw [both,e,mul_assoc]
  linarith

lemma both_one {E F A : Set X} (he : IsOpen E) (hf : IsOpen F)
    (ha : IsOpen A) (h : A ⊆ E ∨ A ⊆ F) : T.gain V A ≤ T.both V E F := by
  have hr : 0 < V.val full := Box.letter.pos V
  rw [both,mul_assoc]
  obtain ⟨i,hi,hs⟩ : ∃ i, tab i ⊆ tabs ∧ tab i ×ˢ A ⊆ twins 0 (1/2) E F := by
    rcases h with h|h
    · exact ⟨0,subset_union_left,(Set.prod_mono_right h).trans subset_union_left⟩
    · refine ⟨1,subset_union_right,?_⟩
      rw [twins,zero_add (1:ℝ)]
      exact (Set.prod_mono_right h).trans subset_union_right
  have hh := T.hidden V (B := Box.letter) (Staged.tested tabs_separate) (tab_open i) hi ha
  rw [tab_volume] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left (T.withLetter.mono V
    ((tab_open i).prod ha) (twins_open he hf _ _) hs) hr.le)
  linarith

end Budget
end
end Shannon
