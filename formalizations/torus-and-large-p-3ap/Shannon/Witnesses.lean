module

public import Shannon.TorusInterval

@[expose] public section

/-! # Explicit witnesses in products of arcs -/

namespace Shannon
noncomputable section
open Set MeasureTheory Alphabet

/-- The nested product alphabet is the usual product measure space. -/
lemma alphabet_powers (A : Alphabet) (n : ℕ) :
    ∃ f : (Fin n → A) ≃ᵐ A.power n, MeasurePreserving f ∧
      (∀ x y, f (x+y) = f x + f y) ∧
      ∀ x, f x ∈ (A.power n).support ↔ ∀ i, x i ∈ A.support := by
  induction n with
  | zero =>
    let f : (Fin 0 → A) ≃ᵐ Torus 0 :=
      ⟨⟨fun _ => 0,fun _ => 0,fun _ => Subsingleton.elim _ _,
        fun _ => Subsingleton.elim _ _⟩,measurable_const,measurable_const⟩
    refine ⟨f,⟨f.measurable,?_⟩,fun _ _ => Subsingleton.elim (α := Torus 0) _ _,
      fun _ => ⟨fun _ i => Fin.elim0 i,fun _ => mem_univ _⟩⟩
    change Measure.map f volume = (volume : Measure (Torus 0))
    apply Measure.ext
    intro E hE
    rw [Measure.map_apply f.measurable hE]
    rcases E.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    have h : E = univ := eq_univ_iff_forall.mpr fun y =>
      (Subsingleton.elim x y) ▸ hx
    rw [h,preimage_univ]
    simp
  | succ n ih =>
    obtain ⟨f,hf,ha,hs⟩ := ih
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A.Space) 0
    have h : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
    refine ⟨e.trans ((MeasurableEquiv.refl _).prodCongr f),
      ((MeasurePreserving.id _).prod hf).comp h,
      fun x y => Prod.ext rfl (ha (e x).2 (e y).2),?_⟩
    intro x
    rw [Fin.forall_fin_succ]
    exact and_congr Iff.rfl (hs (e x).2)

lemma circle_value [Policy] (E : Set UnitAddCircle) (he : MeasurableSet E) (n : ℕ) :
    ((circle E he).power n).value =
    (region {x : Torus n | ∀ i, x i ∈ E} (by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i => he.preimage (measurable_pi_apply i))).value := by
  obtain ⟨f,hf,ha,hs⟩ := alphabet_powers (circle E he) n
  exact Alphabet.equiv f hf ha hs

lemma priced_witness [p : Policy] {E : Set UnitAddCircle} {he : MeasurableSet E} {r : ℝ} (hr : 0 < r)
    (hc : r < @Alphabet.cost p (circle E he)) :
    ∃ n k s : ℕ, 0 < n ∧ ∃ A : Set (Torus n), MeasurableSet A ∧
      (∀ x ∈ A, ∀ i, multiplier k • x i ∈ E) ∧ Captures (multiplier s) A ∧ r^n < volume.real A := by
  by_contra! hn
  apply hc.not_ge
  apply cost_le hr.le
  intro n h
  rw [circle_value]
  apply bound
  rintro k A ⟨ha,hk,s,hc⟩
  exact hn n k s h A ha hk hc

lemma circle_witness {E : Set UnitAddCircle} {he : MeasurableSet E} {r : ℝ} (hr : 0 < r)
    (hc : r < @Alphabet.cost joint (circle E he)) :
    ∃ n k s : ℕ, 0 < n ∧ ∃ A : Set (Torus n), MeasurableSet A ∧
      (∀ x ∈ A, ∀ i, (2^k : ℕ) • x i ∈ E) ∧ Separates (2^s) A ∧ r^n < volume.real A := by
  let _ : Policy := joint
  obtain ⟨n,k,s,hn,A,hA,hk,hc,hv⟩ := priced_witness hr hc
  exact ⟨n,k,s,hn,A,hA,hk,Tested.plain hc False.elim,hv⟩

/-- A high-rate product inside a dyadic pullback of the interval. -/
theorem interval_witness {e : ℝ} (he : 0 < e) (hs : e ≤ 0.4) :
    ∃ n k s : ℕ, 0 < n ∧ ∃ A : Set (Torus n), MeasurableSet A ∧
      (∀ x ∈ A, ∀ i, (2^k : ℕ) • x i ∈ band (-e) 1) ∧ Separates (2^s) A ∧
        ((1 + 0.091 * e) / 2)^n < volume.real A := by
  apply circle_witness (he := (band_open _ _).measurableSet) (by positivity)
  have eq : interval e = circle (band (-e) 1) (band_open _ _).measurableSet := by
    simp [interval,cut,full,circle,(band_open (-e) 1).measurableSet]
  rw [← eq]
  exact torus_interval (regime := joint) he hs

theorem dyadic_lifts {r : ℝ} (hr : 0 < r) (h : r < @Alphabet.cost joint full) :
    ∃ d s : ℕ, 0 < d ∧ ∃ E : Set (Torus d), MeasurableSet E ∧ Lifts (2^s) E ∧
      r^d < volume.real E := by
  obtain ⟨n,_,s,hn,A,ha,_,hs,hv⟩ := circle_witness hr h
  by_contra! hc
  exact hv.not_ge (hs.volume_le hn (by positivity) ha hr (fun d hd E => hc d s hd E))

end
end Shannon
