module

public import Shannon.Strips
public import Shannon.Run

@[expose] public section

/-!
# Keeping a second preimage until the test stops

A tag records a budget and whether the point is free of the endpoint
test. The budget can be recovered by successive readings. The free bit
can remain hidden, even after all these readings agree.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory Alphabet

variable [regime : Policy] {V : Prices} {A B : Alphabet}

theorem Prices.pay_map (V : Prices) {f : B → A} (hm : MeasurePreserving f)
    (hi : Function.Injective f) (ha : ∀ x y, f (x+y) = f x + f y)
    {E : Set A} {F : Set B} (he : MeasurableSet E) (hf : MeasurableSet F)
    (h : ∀ x, f x ∈ E → x ∈ F) : V.pay A E ≤ V.pay B F := by
  apply V.mono
  intro X
  apply move (A := A.cut E ⊗ₐ X) (B := B.cut F ⊗ₐ X)
    (f := Prod.map f id) (hm.prod (MeasurePreserving.id _))
    (hi.prodMap Function.injective_id) (fun x y => Prod.ext (ha x.1 y.1) rfl)
  intro x hx
  have a : f x.1 ∈ (A.cut E).support := hx.1
  rw [cut_support he] at a
  exact ⟨by rw [cut_support hf]; exact h _ a,hx.2⟩

theorem Prices.add_parts (V : Prices) {E F : Set A} (he : MeasurableSet E)
    (hf : MeasurableSet F) (f : A → ℝ)
    (hr : Staged (inside (E ∪ F)) (fun x y z => f x = f y ∧ f y = f z))
    (hd : ∀ x ∈ E, ∀ y ∈ F, f x ≠ f y) :
    V.pay A E + V.pay A F ≤ V.pay A (E ∪ F) := by
  let K (b : Bool) := if b then E else F
  have h : ⋃ i, K i = E ∪ F := by
    ext x
    simp [mem_iUnion,Bool.exists_bool,K,or_comm]
  have hm : ∀ i, MeasurableSet (K i) := by rintro (_|_); exact hf; exact he
  have t := V.parts K hm f (by rwa [h]) (by
    intro i j x hx y hy e
    cases i <;> cases j
    · rfl
    · exact (hd y hy x hx e.symm).elim
    · exact (hd x hx y hy e).elim
    · rfl)
  rw [h,Fintype.sum_bool] at t
  exact t

namespace Probe

structure Tag (A : Alphabet) where
  U : Set A
  hm : MeasurableSet U
  budget : A → ℝ
  hb : Measurable budget
  free : A → Bool
  hf : MeasurableSet {x | free x}
  p : ℕ
  reads : Staged (inside U) (fun x y z =>
    (2^p : ℕ) • x = (2^p : ℕ) • y ∧ budget x = budget y ∧ budget y = budget z)

namespace Tag
variable (T : Tag A) (P : Probe V)

def keep : Set (A × P.base) :=
  {x | x.1 ∈ T.U ∧ x.2 ∈ P.base.support ∧
    (T.free x.1 = true ∨ (T.budget x.1, x.2) ∈ P.sets false)}

lemma measurable : MeasurableSet (T.keep P) :=
  (T.hm.preimage measurable_fst).inter ((P.base.measurable.preimage measurable_snd).inter
    ((T.hf.preimage measurable_fst).union ((P.opens false).measurableSet.preimage
      ((T.hb.comp measurable_fst).prodMk measurable_snd))))

def trim (E : Set A) (h : MeasurableSet E) : Tag A where
  U := T.U ∩ E
  hm := T.hm.inter h
  budget := T.budget
  hb := T.hb
  free := T.free
  hf := T.hf
  p := T.p
  reads := T.reads.weaken fun _ _ _ t => ⟨t.1.1,t.2.1.1,t.2.2.1.1,t.2.2.2⟩

def bill := V.pay (A ⊗ₐ P.base) (T.keep P)

theorem split (E : Set ℝ) (h : MeasurableSet E) :
    (T.trim (T.budget ⁻¹' E) (h.preimage T.hb)).bill P +
    (T.trim (T.budget ⁻¹' E)ᶜ (h.preimage T.hb).compl).bill P ≤ T.bill P := by
  let L := T.trim (T.budget ⁻¹' E) (h.preimage T.hb)
  let R := T.trim (T.budget ⁻¹' E)ᶜ (h.preimage T.hb).compl
  have sub : L.keep P ∪ R.keep P ⊆ T.keep P :=
    fun _ hx => hx.elim (fun h => ⟨h.1.1,h.2⟩) (fun h => ⟨h.1.1,h.2⟩)
  refine le_trans (V.add_parts (A := A ⊗ₐ P.base) (L.measurable P) (R.measurable P)
      (T.budget ∘ Prod.fst) ?_ ?_) (V.pay_mono ((L.measurable P).union (R.measurable P))
      (T.measurable P) sub)
  · apply ((T.reads.mono fun _ _ _ h => h.2).map measurable_fst).weaken
    exact fun _ _ _ t => ⟨(sub t.1).1,(sub t.2.1).1,(sub t.2.2.1).1,congrArg Prod.fst t.2.2.2⟩
  · intro x hx y hy hxy
    have t : T.budget x.1 ∈ E := hx.1.2
    change T.budget x.1 = T.budget y.1 at hxy
    exact hy.1.2 (show T.budget y.1 ∈ E from hxy ▸ t)

theorem stopped {F : Set A} (hm : MeasurableSet F) (hs : F ⊆ T.U)
    (h : F ×ˢ P.base.support ⊆ T.keep P) :
    volume.real F * V.val P.base ≤ T.bill P := by
  have a : (A.cut F).Accepts 0 F := by
    refine ⟨hm,fun x hx => ?_,T.p,Staged.tested ?_⟩
    · rwa [cut_support hm,multiplier_zero,one_smul]
    apply (T.reads.mono fun _ _ _ t => smul_of_dvd (dyadic_dvd T.p) t.1).weaken
    exact fun _ _ _ t => ⟨hs t.1,hs t.2.1,hs t.2.2.1,t.2.2.2⟩
  have b : volume.real F ≤ V.pay A F := a.le.trans (V.bounds _).1
  have t := V.pay_mono (A := A ⊗ₐ P.base) (hm.prod P.base.measurable) (T.measurable P) h
  rw [V.pay_prod (A := A) (B := P.base) hm P.base.measurable,V.pay_full] at t
  exact (mul_le_mul_of_nonneg_right b P.pos.le).trans t

end Tag
end Probe
end
end Shannon
