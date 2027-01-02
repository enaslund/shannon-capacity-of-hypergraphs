module

public import Shannon.Unroll

@[expose] public section

/-!
# Charging a coordinate in a recursive construction

A supporting inequality may involve infinitely many *possible* coordinates.
We apply it to finite cylinders, lifting the first two points of a progression
arbitrarily and then lifting the third by reflection.
-/

namespace Shannon
noncomputable section
open MeasureTheory Set Filter Topology Alphabet
namespace Budget

variable {X Y : Type} [AddCommGroup X] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]
  (T : Budget X) [regime : Policy] (V : Prices)

lemma step_meas {K : Set (Y × X)} (ho : IsOpen K) (n : ℕ) :
    Measurable fun y => T.step V (Prod.mk y ⁻¹' K) n :=
  (V.slice_meas (A := (T.block n).A) (T.tubes ho n)).div_const _

lemma gain_meas {K : Set (Y × X)} (ho : IsOpen K) :
    Measurable fun y => T.gain V (Prod.mk y ⁻¹' K) :=
  Measurable.iSup (f := fun n y => T.step V (Prod.mk y ⁻¹' K) n) fun n => T.step_meas V ho n

omit [CompactSpace X] [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y] regime in
lemma lift {K : Set (Y × X)} [AddCommGroup Y] (n : ℕ) {R : Weak Y}
    (h : ∀ x y z, inside K x y z → R x.1 y.1 z.1)
    (x y z : Y × T.block n)
    (ht : inside {p : Y × T.block n | p.2 ∈ T.inner (Prod.mk p.1 ⁻¹' K) n} x y z) :
    R x.1 y.1 z.1 := by
  obtain ⟨hx,hy,hz,e⟩ := ht
  obtain ⟨a,ha⟩ := T.onto n x.2
  obtain ⟨b,hb⟩ := T.onto n y.2
  have h1 : x.1 + z.1 = y.1 + y.1 := congrArg Prod.fst e
  have h2 : x.2 + z.2 = y.2 + y.2 := congrArg Prod.snd e
  exact h (x.1,a) (y.1,b) (z.1,b+b-a) ⟨hx _ ha,hy _ hb,
    hz _ (by rw [map_sub,map_add,ha,hb,← h2,add_sub_cancel_left]),
    Prod.ext h1 (add_sub_cancel ..)⟩

omit [CompactSpace X] regime in
lemma tube_eq (C : Box) (K : Set (C × X)) (n : ℕ) :
    (add C T).inner K n =
      {p : C × T.block n | p.2 ∈ T.inner (Prod.mk p.1 ⁻¹' K) n} := by
  ext ⟨x,y⟩
  constructor
  · exact fun h b hb => h (x,b) (Prod.ext rfl hb)
  · rintro h ⟨a,b⟩ e
    have he : a = x := congrArg Prod.fst e
    subst a
    exact h b (congrArg Prod.snd e)

lemma read {K : Set (UnitAddCircle × X)} (ho : IsOpen K)
    (g : UnitAddCircle → ℝ) (hg : Measurable g) {p : ℕ} (duty : regime.split ∨ p=0)
    (h : ∀ x y z, inside K x y z →
      2*g y.1 ≤ g x.1 + g z.1 ∧ (g x.1 = g y.1 → (2^p : ℕ) • x.1 = (2^p : ℕ) • y.1)) :
    (∫ r, T.gain V (Prod.mk r ⁻¹' K)) ≤ V.val full * (add Box.letter T).gain V K := by
  let F := fun n r => T.step V (Prod.mk r ⁻¹' K) n
  have hs (r : UnitAddCircle) : IsOpen (Prod.mk r ⁻¹' K) :=
    ho.preimage (continuous_const.prodMk continuous_id)
  have hb (n) : ∀ᵐ r ∂volume, ‖F n r‖ ≤ 1 := Eventually.of_forall fun r => by
    obtain ⟨a,b⟩ := T.step_range V (hs r) n
    exact le_trans (Real.norm_of_nonneg a).le b
  have lim := tendsto_integral_of_dominated_convergence (F := F)
    (f := fun r => T.gain V (Prod.mk r ⁻¹' K)) (fun _ => 1)
    (fun n => (T.step_meas V ho n).aestronglyMeasurable)
    (integrable_const 1) hb (Eventually.of_forall fun r => T.limit V (hs r))
  apply le_of_tendsto_of_tendsto lim (((add Box.letter T).limit V ho).const_mul _)
  refine Eventually.of_forall fun n => ?_
  let B := T.block n
  let W := {s : UnitAddCircle × B | s.2 ∈ T.inner (Prod.mk s.1 ⁻¹' K) n}
  have hw : IsOpen W := T.tubes ho n
  have hp := T.lift (R := fun x y z => 2*g y ≤ g x + g z ∧
    (g x = g y → (2^p : ℕ) • x = (2^p : ℕ) • y)) n h
  have hr : Tested (inside W) fun x y z =>
      (2^0 : ℕ) • x.1 = (2^0 : ℕ) • y.1 ∧ x.1 = y.1 ∧ x.1 = z.1 := by
    apply (Staged.measure (fun x : UnitAddCircle × B => g x.1) (hg.comp measurable_fst)
      (fun x y z he => (hp x y z he).1)).tested.trans
    have aux (x y z : UnitAddCircle × B) (he : inside W x y z) (e : x.1 = y.1) :
        (2^0 : ℕ) • x.1 = (2^0 : ℕ) • y.1 ∧ x.1 = y.1 ∧ x.1 = z.1 := by
      have a : x.1 + z.1 = y.1 + y.1 := congrArg Prod.fst he.2.2.2
      rw [e] at a ⊢
      exact ⟨rfl,rfl,(add_left_cancel a).symm⟩
    rcases duty with d|rfl
    · exact .check d (AddMonoidHom.fst _ _) measurable_fst p univ MeasurableSet.univ
        (fun _ _ _ _ => ⟨iff_of_true trivial trivial,iff_of_true trivial trivial⟩)
        (fun x y z e _ => (hp x y z e.1).2 e.2.1)
        (.done fun x y z e => aux x y z e.1.1 (e.2 trivial))
    · refine .done fun x y z e => aux x y z e.1 ?_
      simpa using (hp x y z e.1).2 e.2.1
  let f := fun r => V.pay B.A (Prod.mk r ⁻¹' W)
  have hf : Measurable f := V.slice_meas hw
  have hi : Integrable f :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun r => by
      have ha : MeasurableSet (Prod.mk r ⁻¹' W) :=
        (hw.preimage (continuous_const.prodMk continuous_id)).measurableSet
      rw [Real.norm_eq_abs,abs_of_nonneg (V.pay_nonneg _ _)]
      exact (V.pay_upper ha).trans measureReal_le_one)
  have hi' := V.integrateTests (A := full) (B := B.A) (g := id) (p := 0)
    measurable_id hw.measurableSet hr hw (fun _ _ => id) hf hi (fun _ => le_rfl)
  change (∫ r, f r / V.val B.A) ≤ V.val full * V.share (Box.letter ⊠ᵇ B)
    ((add Box.letter T).inner K n)
  rw [integral_div,Prices.share,tube_eq]
  change _ ≤ V.val full * (V.pay (full ⊗ₐ B.A) W / V.val (full ⊗ₐ B.A))
  rw [V.prod,←mul_div_assoc,mul_div_mul_left _ _ (Box.letter.pos V).ne']
  exact div_le_div_of_nonneg_right hi' (B.pos V).le

end Budget
end
end Shannon
