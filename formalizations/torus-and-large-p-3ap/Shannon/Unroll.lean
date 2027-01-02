module

public import Shannon.Budget

@[expose] public section

namespace Shannon
noncomputable section
open MeasureTheory Set Filter Topology Alphabet

namespace Budget
variable {X Y : Type} [AddCommGroup X] [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup Y] [TopologicalSpace Y] [CompactSpace Y]
  (T : Budget X) (U : Budget Y) [regime : Policy] (V : Prices)

lemma unroll {f : X → Y} (c : Continuous f) {g : ℕ → ℕ} (hg : Tendsto g atTop atTop)
    (F : ∀ n, T.block (g n) → U.block n)
    (hm : ∀ n, Box.Rearrange (T.block (g n)) (U.block n) (F n))
    (hp : ∀ n x, F n (T.proj (g n) x) = U.proj n (f x))
    (hv : ∀ n, V.val (T.block (g n)).A = V.val (U.block n).A)
    {E : Set Y} (he : IsOpen E) :
    U.gain V E ≤ T.gain V (f ⁻¹' E) := by
  have ha := he.preimage c
  apply le_of_tendsto_of_tendsto (U.limit V he) ((T.limit V ha).comp hg)
  refine Eventually.of_forall fun n => ?_
  have hs : F n ⁻¹' U.inner E n ⊆ T.inner (f ⁻¹' E) (g n) := by
    rintro _ ht x rfl
    exact ht _ (hp _ _).symm
  simp only [Function.comp_apply,step,Prices.share,hv]
  exact div_le_div_of_nonneg_right (V.pay_move (T.inner_open ha _).measurableSet
    (U.inner_open he _).measurableSet (hm n) hs) ((U.block n).pos V).le

lemma affine [IsTopologicalAddGroup X] {a : ℤ} {w : ℕ} (ha : |a| = (2:ℤ)^w)
    (t : X) {E : Set X} (he : IsOpen E) :
    T.gain V E ≤ T.gain V ((fun x => a • x + t) ⁻¹' E) := by
  have ho := he.preimage (show Continuous fun x : X => a • x + t by fun_prop)
  apply le_of_tendsto_of_tendsto (T.limit V he) (T.limit V ho)
  refine Eventually.of_forall fun n => ?_
  let B := T.block n
  let f : B →+ B := a • AddMonoidHom.id B.A.Space
  have hf : MeasurePreserving f := Measure.measurePreserving_zsmul volume
    (show a ≠ 0 from abs_pos.mp (ha.symm ▸ (by positivity : (0:ℤ) < 2^w)))
  have hw (x y) (h : f x = f y) : (2^w : ℕ) • x = (2^w : ℕ) • y := by
    change a • x = a • y at h
    rw [← natCast_zsmul,← natCast_zsmul]
    push_cast
    rw [← ha]
    rcases abs_choice a with e|e
    · rwa [e]
    rw [e,neg_smul,neg_smul,h]
  have hk := (T.inner_open he n).measurableSet
  have hx := V.pay_affine hk f hf hw (T.proj n t)
  refine div_le_div_of_nonneg_right (hx.trans (V.pay_mono
    (hk.preimage (hf.measurable.add_const _)) (T.inner_open ho n).measurableSet ?_)) (B.pos V).le
  rintro _ h x rfl
  exact h _ (by rw [map_add,map_zsmul]; rfl)

end Budget

namespace Tree

abbrev unpack (x : Tree) : UnitAddCircle × Tree × Tree := (head x,branch false x,branch true x)

@[fun_prop] lemma unpack_cont : Continuous unpack :=
  head_cont.prodMk ((branch_cont false).prodMk (branch_cont true))

variable [regime : Policy] (V : Prices)

lemma unroll {E : Set (UnitAddCircle × Tree × Tree)} (he : IsOpen E) :
    (Budget.add Box.letter (budget.pair budget)).gain V E ≤ budget.gain V (unpack ⁻¹' E) :=
  budget.unroll (Budget.add Box.letter (budget.pair budget)) V unpack_cont
    (tendsto_add_atTop_nat 1) (fun _ => id)
    (fun _ => Box.Rearrange.id _) (fun _ _ => rfl) (fun _ => rfl) he

end Tree
end
end Shannon
