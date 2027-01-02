module

public import Shannon.Prices

@[expose] public section

/-!
# A measurable ordered quotient

Read a first group of coordinates. On triples surviving the readings
the same piece must be chosen, and the read coordinates must agree up
to bounded torsion. The price of each unused section can then
be counted in full.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory Alphabet

namespace Alphabet
open scoped Classical
variable {A B X : Alphabet} {ι : Type} [Fintype ι]

abbrev cut (A : Alphabet) (E : Set A) : Alphabet :=
  { A with support := if MeasurableSet E then E else ∅, measurable := by split <;> simp_all }


lemma cut_support {E : Set A} (he : MeasurableSet E) : (A.cut E).support = E := by
  change (if MeasurableSet E then E else ∅) = E
  simp [he]

variable [regime : Policy]

def Reads (K : Set (A × B)) (P : ι → Set A) (p : ℕ) :=
  Tested (inside K) fun x y z =>
    (multiplier p) • x.1 = (multiplier p) • y.1 ∧
    ∀ i, (x.1 ∈ P i ↔ y.1 ∈ P i) ∧ (x.1 ∈ P i ↔ z.1 ∈ P i)

lemma separate_pieces {T : ι → Set B} {P : ι → Set A} {p s : ℕ}
    (ht : ∀ i, Captures (multiplier s) (T i)) (hp : ∀ i, MeasurableSet (P i))
    (hd : Pairwise (Function.onFun Disjoint P))
    (hr : Reads (⋃ i, P i ×ˢ T i) P p) :
    Captures (multiplier (max p s)) (⋃ i, P i ×ˢ T i) := by
  let U := ⋃ i, P i ×ˢ T i
  let R : Weak (A × B) := fun x y z => inside U x y z ∧
    (multiplier p) • x.1 = (multiplier p) • y.1 ∧
    ∀ i, (x.1 ∈ P i ↔ y.1 ∈ P i) ∧ (x.1 ∈ P i ↔ z.1 ∈ P i)
  have h : Tested (inside U) R := (Tested.done fun _ _ _ => id).both hr
  have mem {x : A × B} (hx : x ∈ U) (i : ι) (h : x.1 ∈ P i) : x.2 ∈ T i := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    rw [show i = j from by by_contra e; exact disjoint_left.mp (hd e) h hj.1]
    exact hj.2
  let Q : ι → Weak (A × B) := fun i x y _ =>
    x.1 ∈ P i → (multiplier s) • x.2 = (multiplier s) • y.2
  have g (i : ι) : Tested R (Q i) := by
    apply Tested.onSet (E := Prod.fst ⁻¹' P i) ((hp i).preimage measurable_fst)
      (fun _ _ _ h => h.2.2 i)
    apply (Tested.hom (ht i) measurable_snd (fun _ _ => rfl)).weaken
    rintro x y z ⟨h,hx⟩
    obtain ⟨hy,hz⟩ := h.2.2 i
    exact ⟨mem h.1.1 _ hx,mem h.1.2.1 _ (hy.mp hx),mem h.1.2.2.1 _ (hz.mp hx),
      congrArg Prod.snd h.1.2.2.2⟩
  apply h.trans
  apply ((Tested.done fun _ _ _ => id).both (Tested.all g)).mono
  rintro x y z ⟨hr',hq⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hr'.1.1
  exact Prod.ext (smul_of_dvd (multiplier_dvd (le_max_left p s)) hr'.2.1)
    (smul_of_dvd (multiplier_dvd (le_max_right p s)) (hq i hi.1))

lemma sum_bound (D : ι → Alphabet) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {r : ℝ}
    (h : ∀ (k s : ℕ) (T : ∀ i, Set (D i)),
      (∀ i, (D i).Accepts k (T i)) → (∀ i, Captures (multiplier s) (T i)) →
      ∑ i, w i * volume.real (T i) ≤ r) : ∑ i, w i * (D i).value ≤ r := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / ((∑ i, w i) + 1)
  have ha : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun i _ => hw i)
  have hd : 0 < δ := by unfold δ; positivity
  have chooseT (i : ι) : ∃ k E, (D i).Accepts k E ∧ (D i).value ≤ volume.real E + δ := by
    obtain ⟨_,⟨k,E,he,rfl⟩,hu⟩ := exists_lt_of_lt_csSup ⟨0,(D i).zero⟩
      (show (D i).value - δ < sSup (D i).payments from sub_lt_self _ hd)
    exact ⟨k,E,he,(sub_le_iff_le_add.mp hu.le)⟩
  choose k E he hl using chooseT
  let m := Finset.univ.sup k
  choose F hf eq using fun i => (he i).raise (show k i ≤ m from Finset.le_sup
    (f := k) (Finset.mem_univ _))
  choose n hn using fun i => (hf i).2.2
  have hh := h m (Finset.univ.sup n) F hf (fun i => (hn i).power
    (Finset.le_sup (f := n) (Finset.mem_univ _)))
  have hc : (∑ i, w i) * δ ≤ ε := by
    rw [show δ = ε / _ from rfl,← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  apply le_trans _ (add_le_add hh hc)
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_add,eq]
  exact mul_le_mul_of_nonneg_left (hl i) (hw i)

lemma pieces {K : Set (A × B)} (hk : MeasurableSet K) {P : ι → Set A}
    {F : ι → Set B} (hp : ∀ i, MeasurableSet (P i)) (hf : ∀ i, MeasurableSet (F i))
    (hd : Pairwise (Function.onFun Disjoint P)) (hc : ∀ i, P i ×ˢ F i ⊆ K)
    {p : ℕ} (hr : Reads K P p) (X : Alphabet) :
    ∑ i, volume.real (P i) * (B.cut (F i) ⊗ₐ X).value ≤
      ((A ⊗ₐ B).cut K ⊗ₐ X).value := by
  let D := fun i => B.cut (F i) ⊗ₐ X
  refine sum_bound D _ (fun _ => measureReal_nonneg) ?_
  intro k s T ht hs
  let G : ι → Set (B × X) := fun i => T i
  let Q := fun i => (fun x : A => (multiplier k) • x) ⁻¹' P i
  have hq (i : ι) : MeasurableSet (Q i) := (hp i).preimage (A.expand _).measurable
  have hq' : Pairwise (Function.onFun Disjoint Q) :=
    fun _ _ e => Disjoint.preimage _ (hd e)
  let U : Set (A × B × X) := ⋃ i, Q i ×ˢ G i
  have hu (i : ι) : MeasurableSet (Q i ×ˢ G i) := (hq i).prod (ht i).1
  have he : volume.real U = ∑ i, volume.real (P i) * volume.real (T i) := by
    have hdis : Pairwise (Function.onFun Disjoint
        (fun i => Q i ×ˢ G i)) := by
      intro i j hij
      exact disjoint_left.mpr fun x hx hx' => disjoint_left.mp (hq' hij) hx.1 hx'.1
    rw [show volume.real U = _ from measureReal_iUnion_fintype hdis hu]
    apply Finset.sum_congr rfl
    intro i _
    exact (measureReal_prod_prod _ _).trans (congrArg (· * volume.real (T i))
      ((A.expand k).measureReal_preimage (hp i).nullMeasurableSet))
  let f : (A × B × X) → A × B := fun x => (multiplier k) • (x.1,x.2.1)
  have hm : Measurable f := ((A ⊗ₐ B).expand k).measurable.comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hu' (x : A × B × X) (hx : x ∈ U) : f x ∈ K ∧ (multiplier k) • x.2.2 ∈ X.support := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have hT := (ht i).2.1 _ hi.2
    have hB : (multiplier k) • x.2.1 ∈ (B.cut (F i)).support := hT.1
    rw [cut_support (hf _)] at hB
    exact ⟨hc i ⟨hi.1,hB⟩,hT.2⟩
  have hR : Reads (B := B ⊗ₐ X) U Q (p+k) := by
    refine ((Tested.hom hr hm (fun x y => smul_add (multiplier k) (x.1,x.2.1) (y.1,y.2.1))).weaken (T := inside U) ?_).mono ?_
    · rintro x y z ⟨a,b,c,e⟩
      exact ⟨(hu' _ a).1,(hu' _ b).1,(hu' _ c).1,by
        unfold f
        rw [← smul_add,← smul_add]
        exact congrArg ((multiplier k) • ·) (congrArg (fun t => (t.1,t.2.1)) e)⟩
    · rintro x y z ⟨h,h'⟩
      refine ⟨smul_of_dvd (multiplier_mul p k) ?_,h'⟩
      rw [mul_smul,mul_smul]
      exact h
  let e := MeasurableEquiv.prodAssoc (α := A.Space) (β := B.Space) (γ := X.Space)
  have me : MeasurePreserving e := measurePreserving_prodAssoc _ _ _
  have huM : MeasurableSet U := MeasurableSet.iUnion hu
  have sep := separate_pieces (B := B ⊗ₐ X) (T := G) hs hq hq' hR
  have hA : ((A ⊗ₐ B).cut K ⊗ₐ X).Accepts k (e ⁻¹' U) := by
    refine ⟨huM.preimage me.measurable,?_,max (p+k) s,?_⟩
    · intro x hx
      obtain ⟨hf,hx⟩ := hu' (e x) hx
      exact ⟨by rw [cut_support hk]; exact hf,hx⟩
    · let F : (A × B) × X →+ A × B × X := AddMonoidHom.mk' e (fun _ _ => rfl)
      apply sep.preimage F me.measurable
      intro x y h
      apply (show Function.Injective F from e.injective)
      rw [map_nsmul,map_nsmul]
      exact h
  rw [← he,← me.measureReal_preimage huM.nullMeasurableSet]
  exact hA.le

end Alphabet

namespace Prices
variable [regime : Policy] (V : Prices) {A B : Alphabet} {ι : Type} [Fintype ι]

def pay (A : Alphabet) (E : Set A) := V.val (A.cut E)

lemma pay_nonneg (A : Alphabet) (E : Set A) : 0 ≤ V.pay A E := V.nonnegative _

lemma rectangles {K : Set (A × B)} (hk : MeasurableSet K) {P : ι → Set A}
    {F : ι → Set B} (hp : ∀ i, MeasurableSet (P i)) (hf : ∀ i, MeasurableSet (F i))
    (hd : Pairwise (Function.onFun Disjoint P)) (hc : ∀ i, P i ×ˢ F i ⊆ K)
    {p : ℕ} (hr : Alphabet.Reads K P p) :
    ∑ i, volume.real (P i) * V.pay B (F i) ≤ V.pay (A ⊗ₐ B) K :=
  V.compare _ _ _ (fun _ => measureReal_nonneg) (pieces hk hp hf hd hc hr)

lemma mono {D C : Alphabet} (h : ∀ X : Alphabet, (D ⊗ₐ X).value ≤ (C ⊗ₐ X).value) :
    V.val D ≤ V.val C := by
  simpa using V.compare (ι := Unit) C (fun _ => D) (fun _ => 1) (fun _ => zero_le_one)
    (by simpa using h)

lemma pay_mono {E F : Set A} (he : MeasurableSet E) (hf : MeasurableSet F) (h : E ⊆ F) :
    V.pay A E ≤ V.pay A F := by
  apply V.mono
  intro X
  apply Alphabet.move (A := A.cut E ⊗ₐ X) (B := A.cut F ⊗ₐ X) (f := id) (MeasurePreserving.id _) Function.injective_id (fun _ _ => rfl)
  intro x hx
  have hh : x.1 ∈ (A.cut E).support := hx.1
  rw [cut_support he] at hh
  exact ⟨by rw [cut_support hf]; exact h hh,hx.2⟩

lemma pay_full (A : Alphabet) : V.pay A A.support = V.val A := by
  have e : A.cut A.support = A := by
    unfold cut
    simp [A.measurable]
  rw [pay,e]

lemma pay_prod {E : Set A} {F : Set B} (he : MeasurableSet E) (hf : MeasurableSet F) :
    V.pay (A ⊗ₐ B) (E ×ˢ F) = V.pay A E * V.pay B F := by
  have e : (A ⊗ₐ B).cut (E ×ˢ F) = A.cut E ⊗ₐ B.cut F := by
    simp [cut,Alphabet.prod,he,hf,he.prod hf]
  rw [pay,e,V.prod]; rfl

end Prices
end
end Shannon
