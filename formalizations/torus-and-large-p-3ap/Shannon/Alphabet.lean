module

public import Shannon.Multipliers

@[expose] public section

/-!
# Measurable alphabets and products

The two multipliers in a witness play different roles. One projects
into the alphabet, the other annihilates surviving steps. Keeping them
separate permits common projections by a change of variables.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory

section
variable [regime : Policy] {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [AddCommGroup X] [AddCommGroup Y] {E : Set X} {F : Set Y} {p q : ℕ}

lemma Captures.preimage (h : Captures q E) (f : Y →+ X)
    (hf : Measurable f) (he : ∀ x y, q • f x = q • f y → p • x = p • y) :
    Captures p (f ⁻¹' E) :=
  ((Tested.hom h hf (map_add f)).weaken (T := inside (f ⁻¹' E)) (fun x y z ⟨hx,hy,hz,e⟩ =>
    ⟨hx,hy,hz,by rw [← map_add,← map_add,e]⟩)).mono fun x y _ => he x y

lemma Captures.power (h : Captures (multiplier p) E) (hq : p ≤ q) :
    Captures (multiplier q) E :=
  h.of_dvd (multiplier_dvd hq)

lemma Captures.prod (h : Captures q E) (h' : Captures q F) :
    Captures q (E ×ˢ F) := by
  have hx := (Tested.hom h measurable_fst (fun _ _ => rfl)).weaken (T := inside (E ×ˢ F))
    (fun _ _ _ ⟨a,b,c,e⟩ => ⟨a.1,b.1,c.1,congrArg Prod.fst e⟩)
  have hy := (Tested.hom h' measurable_snd (fun _ _ => rfl)).weaken (T := inside (E ×ˢ F))
    (fun _ _ _ ⟨a,b,c,e⟩ => ⟨a.2,b.2,c.2,congrArg Prod.snd e⟩)
  exact (hx.both hy).mono fun _ _ _ e => Prod.ext e.1 e.2

lemma Captures.section_left {K : Set (X × Y)} (h : Captures q K) (x : X) :
    Captures q (Prod.mk x ⁻¹' K) :=
  ((Tested.map h (measurable_const.prodMk measurable_id) (fun _ _ => by ext <;> simp)).weaken
    (T := inside (Prod.mk x ⁻¹' K)) (fun _ _ _ ⟨a,b,c,e⟩ =>
      ⟨a,b,c,Prod.ext rfl e⟩)).mono fun _ _ _ e => congrArg Prod.snd e
end

structure Alphabet where
  Space : Type
  [group : AddCommGroup Space]
  [measure : MeasureSpace Space]
  [prob : IsProbabilityMeasure (volume : Measure Space)]
  scale : ∀ k : ℕ, 0 < k → MeasurePreserving (fun x : Space => k • x)
  support : Set Space
  measurable : MeasurableSet support

attribute [instance] Alphabet.group Alphabet.measure Alphabet.prob
instance : CoeSort Alphabet Type := ⟨Alphabet.Space⟩

namespace Alphabet
variable (A B D : Alphabet)

abbrev prod : Alphabet where
  Space := A × B
  scale k hk := (A.scale k hk).prod (B.scale k hk)
  support := A.support ×ˢ B.support
  measurable := A.measurable.prod B.measurable

infixr:65 " ⊗ₐ " => Shannon.Alphabet.prod

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) where
  measure_univ := by simp

abbrev circle (E : Set UnitAddCircle) (h : MeasurableSet E) : Alphabet where
  Space := UnitAddCircle
  scale _ := nsmul_preserves
  support := E
  measurable := h

abbrev region {n : ℕ} (E : Set (Torus n)) (h : MeasurableSet E) : Alphabet where
  Space := Torus n
  scale _ := stretch n
  support := E
  measurable := h

abbrev full := circle univ MeasurableSet.univ

def vol : ℝ := volume.real A.support

variable [regime : Policy]

lemma expand (k : ℕ) :
    MeasurePreserving (fun x : A => multiplier k • x) :=
  A.scale _ (multiplier_pos k)

def Accepts (k : ℕ) (E : Set A) :=
  MeasurableSet E ∧ (∀ x ∈ E, multiplier k • x ∈ A.support) ∧ ∃ s : ℕ, Captures (multiplier s) E

def payments : Set ℝ :=
  {x | ∃ (k : ℕ) (E : Set A), A.Accepts k E ∧ x = volume.real E}

def value := sSup A.payments

lemma zero : 0 ∈ A.payments := by
  refine ⟨0,∅,⟨MeasurableSet.empty,by simp,0,?_⟩,by simp⟩
  exact .done fun _ _ _ h => False.elim h.1

lemma upper : ∀ x ∈ A.payments, x ≤ A.vol := by
  rintro _ ⟨k,E,⟨_,hs,_⟩,rfl⟩
  rw [vol,← (A.expand k).measureReal_preimage A.measurable.nullMeasurableSet]
  exact measureReal_mono hs

lemma value_le : A.value ≤ A.vol := csSup_le ⟨0,A.zero⟩ A.upper

variable {A B D}

lemma Accepts.le {k} {E : Set A} (h : A.Accepts k E) : volume.real E ≤ A.value :=
  le_csSup ⟨_,A.upper⟩ ⟨k,E,h,rfl⟩

lemma nonneg (A : Alphabet) : 0 ≤ A.value := le_csSup ⟨_,A.upper⟩ A.zero

lemma bound {r : ℝ} (h : ∀ k E, A.Accepts k E → volume.real E ≤ r) : A.value ≤ r :=
  csSup_le ⟨_,A.zero⟩ (by rintro _ ⟨k,E,hE,rfl⟩; exact h k E hE)

lemma Accepts.raise {E : Set A} {k p} (h : A.Accepts k E) (hp : k ≤ p) :
    ∃ F : Set A, A.Accepts p F ∧ volume.real F = volume.real E := by
  obtain ⟨a,ha⟩ := multiplier_dvd hp
  have hav : 0 < a := Nat.pos_of_dvd_of_pos
    (show a ∣ multiplier p by rw [ha]; exact dvd_mul_left _ _) (multiplier_pos p)
  let f : A →+ A := a • AddMonoidHom.id A
  have hm : MeasurePreserving f := A.scale _ hav
  obtain ⟨he,h,s,hs⟩ := h
  refine ⟨f ⁻¹' E,⟨he.preimage hm.measurable,?_,s+p,hs.preimage f hm.measurable ?_⟩,
    hm.measureReal_preimage he.nullMeasurableSet⟩
  · intro x hx
    rw [ha,mul_smul]
    exact h _ hx
  intro x y hh
  apply smul_of_dvd ((Nat.mul_dvd_mul (dvd_refl _) (show a ∣ multiplier p by
    rw [ha]; exact dvd_mul_left _ _)).trans (multiplier_mul s p))
  rw [mul_smul,mul_smul]
  exact hh

lemma Accepts.product {E : Set A} {F : Set B} {k} (he : A.Accepts k E) (hf : B.Accepts k F) :
    (A ⊗ₐ B).Accepts k (E ×ˢ F) := by
  obtain ⟨hm,ha,s,hs⟩ := he
  obtain ⟨hm',hb,t,ht⟩ := hf
  exact ⟨hm.prod hm',fun x hx => ⟨ha _ hx.1,hb _ hx.2⟩,max s t,
    (hs.power (le_max_left _ _)).prod (ht.power (le_max_right _ _))⟩

lemma lower_prod (A B : Alphabet) : A.value * B.value ≤ (A ⊗ₐ B).value := by
  rcases (nonneg B).eq_or_lt with hb|hb
  · simp [← hb, nonneg]
  rw [← le_div_iff₀ hb]
  apply bound
  intro p E he
  rcases (measureReal_nonneg (μ := volume) (s := E)).eq_or_lt with hm|hm
  · rw [← hm]
    exact div_nonneg (nonneg _) hb.le
  rw [le_div_iff₀ hb, mul_comm, ← le_div_iff₀ hm]
  apply bound
  intro q F hf
  obtain ⟨E',he',heq⟩ := he.raise (le_max_left p q)
  obtain ⟨F',hf',hfq⟩ := hf.raise (le_max_right p q)
  rw [le_div_iff₀ hm, mul_comm,← heq,← hfq,← measureReal_prod_prod]
  exact (he'.product hf').le

omit regime in
lemma sections {X Y : Type} [MeasureSpace X] [MeasureSpace Y]
    [IsFiniteMeasure (volume : Measure X)] [IsFiniteMeasure (volume : Measure Y)]
    {E : Set (X × Y)} (hE : MeasurableSet E) :
    volume.real E = ∫ x, volume.real (Prod.mk x ⁻¹' E) := by
  have he (x : X) : (∫ y, E.indicator (1 : X × Y → ℝ) (x,y)) =
      volume.real (Prod.mk x ⁻¹' E) :=
    integral_indicator_one (hE.preimage (measurable_const.prodMk measurable_id))
  simp_rw [← he]
  rw [← integral_prod _ ((integrable_const _).indicator hE),integral_indicator_one hE]
  rfl

lemma upper_prod (A B : Alphabet) : (A ⊗ₐ B).value ≤ A.vol * B.value := by
  apply bound
  rintro k E ⟨hE,hw,s,h⟩
  let T := (fun x : A => multiplier k • x) ⁻¹' A.support
  have ht := A.measurable.preimage (A.expand k).measurable
  have he (x : A) : volume.real (Prod.mk x ⁻¹' E) ≤ T.indicator (fun _ => B.value) x := by
    by_cases hx : x ∈ T
    · rw [indicator_of_mem hx]
      apply Accepts.le (k := k)
      exact ⟨hE.preimage (measurable_const.prodMk measurable_id),fun y hy => (hw _ hy).2,
        s,h.section_left x⟩
    · rw [indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' E = (∅ : Set B) :=
        Set.eq_empty_of_forall_notMem (fun _ hy => hx (hw _ hy).1)
      simp [this]
  change Set (A × B) at E
  have hm : Integrable (E.indicator (1 : A × B → ℝ)) (volume.prod volume) :=
    (integrable_const _).indicator hE
  have hi : Integrable (fun x : A => volume.real (Prod.mk x ⁻¹' E)) := by
    convert hm.integral_prod_left using 1
    ext x
    exact (integral_indicator_one (hE.preimage (measurable_const.prodMk measurable_id))).symm
  have h₁ := integral_mono hi ((integrable_const B.value).indicator ht) he
  rw [← sections hE,integral_indicator_const _ ht,smul_eq_mul,(A.expand k).measureReal_preimage
    A.measurable.nullMeasurableSet] at h₁
  exact h₁

lemma move {f : B → A} (hm : MeasurePreserving f) (hi : Function.Injective f)
    (ha : ∀ x y, f (x+y) = f x + f y) (hs : ∀ x, f x ∈ A.support → x ∈ B.support) :
    A.value ≤ B.value := by
  let F : B →+ A := AddMonoidHom.mk' f ha
  apply bound
  rintro k E ⟨he,h,s,h'⟩
  rw [← hm.measureReal_preimage he.nullMeasurableSet]
  apply Accepts.le (k := k)
  refine ⟨he.preimage hm.measurable,fun x hx => hs _ ?_,s,h'.preimage F hm.measurable ?_⟩
  · change F _ ∈ A.support
    rw [map_nsmul]
    exact h _ hx
  intro x y hxy
  apply (show Function.Injective F from hi)
  rw [map_nsmul,map_nsmul]
  exact hxy

lemma equiv (e : B ≃ᵐ A) (hm : MeasurePreserving e)
    (ha : ∀ x y, e (x+y) = e x + e y) (hs : ∀ x, e x ∈ A.support ↔ x ∈ B.support) :
    A.value = B.value := by
  apply le_antisymm (move hm e.injective ha fun x => (hs x).mp)
  apply move (hm.symm e) e.symm.injective
  · intro x y
    apply e.injective
    rw [e.apply_symm_apply,ha,e.apply_symm_apply,e.apply_symm_apply]
  · intro x hx
    simpa only [e.apply_symm_apply] using (hs (e.symm x)).mpr hx

lemma comm (A B : Alphabet) : (A ⊗ₐ B).value = (B ⊗ₐ A).value :=
  equiv MeasurableEquiv.prodComm Measure.measurePreserving_swap (fun _ _ => rfl)
    (fun _ => and_comm)

lemma assoc (A B D : Alphabet) : ((A ⊗ₐ B) ⊗ₐ D).value = (A ⊗ₐ B ⊗ₐ D).value := by
  symm
  exact equiv MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc _ _ _)
    (fun _ _ => rfl) (fun _ => and_assoc.symm)

lemma swap (A B D : Alphabet) : (A ⊗ₐ B ⊗ₐ D).value = (B ⊗ₐ A ⊗ₐ D).value := by
  rw [← assoc,← assoc]
  exact equiv (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _))
    (Measure.measurePreserving_swap.prod (MeasurePreserving.id _)) (fun _ _ => rfl)
    fun x => and_congr and_comm Iff.rfl

end Alphabet
end
end Shannon
