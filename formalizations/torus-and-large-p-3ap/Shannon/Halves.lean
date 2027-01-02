module

public import Shannon.Partition

@[expose] public section

/-!
# Charging two indistinguishable lifts

Encode the two possible suffixes by adjoining one extra physical
letter in two antipodal intervals. Dividing the intervals in half
loses at most a factor two. This follows before passing to prices,
using that the halves are translates of the same alphabet.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory Alphabet Filter Topology

section
variable [regime : Policy]

lemma Alphabet.union_bound {B : Alphabet} {E F : Set B} (he : MeasurableSet E)
    (hf : MeasurableSet F) (A : Alphabet) :
    (B.cut (E ∪ F) ⊗ₐ A).value ≤ (B.cut E ⊗ₐ A).value + (B.cut F ⊗ₐ A).value := by
  apply bound
  rintro k K ⟨hk,hs,n,h⟩
  let f : B × A → B := fun x => (multiplier k) • x.1
  have hm : MeasurableSet (f ⁻¹' E) := he.preimage ((B.expand k).measurable.comp measurable_fst)
  have a : (B.cut E ⊗ₐ A).Accepts k (K ∩ f ⁻¹' E) :=
    ⟨hk.inter hm,fun _ g => ⟨by rw [cut_support he]; exact g.2,(hs _ g.1).2⟩,
     n,h.weaken fun _ _ _ g => ⟨g.1.1,g.2.1.1,g.2.2.1.1,g.2.2.2⟩⟩
  have b : (B.cut F ⊗ₐ A).Accepts k (K \ f ⁻¹' E) := by
    refine ⟨hk.diff hm,?_,n,h.weaken fun _ _ _ g =>
      ⟨g.1.1,g.2.1.1,g.2.2.1.1,g.2.2.2⟩⟩
    intro x hx
    have ht : f x ∈ (B.cut (E ∪ F)).support := (hs x hx.1).1
    rw [cut_support (he.union hf)] at ht
    exact ⟨by rw [cut_support hf]; exact ht.resolve_left hx.2,(hs x hx.1).2⟩
  apply le_trans _ (add_le_add a.le b.le)
  rw [measureReal_inter_add_sdiff hm]

lemma Prices.halves (V : Prices) {B : Box} {E K : Set B}
    (he : MeasurableSet E) (hk : MeasurableSet K) (t : B)
    (hs : volume (K \ (E ∪ (·+t) ⁻¹' E)) = 0) :
    V.share B K ≤ 2 * V.share B E := by
  have h₀ : V.pay B.A K ≤ 2 * V.pay B.A E := by
    rw [mul_comm (2:ℝ),← div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_eq_inv_mul]
    apply V.weighted (by norm_num)
    intro A
    let D := (·+t) ⁻¹' E
    have hd : MeasurableSet D := he.preimage (measurable_id.add_const _)
    have hh := Alphabet.remove (B := B.A) hk (he.union hd) A
    have hD : volume.real (K \ (E ∪ D)) = 0 := by rw [measureReal_def,hs]; rfl
    rw [hD,zero_mul,add_zero] at hh
    have ht : (B.A.cut D ⊗ₐ A).value ≤ (B.A.cut E ⊗ₐ A).value := by
      apply le_trans (value_affine (B := B) hd (AddMonoidHom.id _)
        (MeasurePreserving.id _) (w := 0) (fun _ _ e => congrArg _ e) (-t) A)
      have eq : (fun x => AddMonoidHom.id B.A.Space x + -t) ⁻¹' D = E := by
        ext z
        simp [D]
      rw [eq]
    have ha := hh.trans (Alphabet.union_bound he hd A)
    linarith
  rw [share,share,←mul_div_assoc]
  exact div_le_div_of_nonneg_right h₀ (B.pos V).le

end
variable {X : Type}

def twins (l w : ℝ) (E F : Set X) : Set (UnitAddCircle × X) :=
  (band l (l+w) ×ˢ E) ∪ (band (l+1) (l+1+w) ×ˢ F)

lemma twins_open [TopologicalSpace X] {E F : Set X} (he : IsOpen E) (hf : IsOpen F)
    (l w : ℝ) : IsOpen (twins l w E F) :=
  ((band_open _ _).prod he).union ((band_open _ _).prod hf)

lemma antipodal {l w : ℝ} (hw : w ≤ 1) :
    Disjoint (band l (l+w)) (band (l+1) (l+1+w)) := by
  apply disjoint_left.mpr
  rintro z ⟨x,⟨a,b⟩,rfl⟩ ⟨y,⟨c,d⟩,e⟩
  have := angle_inj (by linarith) (by linarith) e
  linarith

namespace Budget
variable [AddCommGroup X] [TopologicalSpace X] [CompactSpace X] (T : Budget X)
abbrev withLetter := add Box.letter T

omit [CompactSpace X] in
lemma twins_inner (E F : Set X) (l w : ℝ) (hw : w ≤ 1) (n) :
    T.withLetter.inner (twins l w E F) n = twins l w (T.inner E n) (T.inner F n) := by
  rw [tube_eq]
  ext ⟨x,y⟩
  have hd : x ∈ band l (l+w) → x ∈ band (l+1) (l+1+w) → False :=
    fun a b => disjoint_left.mp (antipodal hw) a b
  obtain ⟨u,rfl⟩ := T.onto n y
  constructor
  · intro h
    rcases (show (x,u) ∈ twins l w E F from h _ rfl) with h'|h'
    · refine Or.inl ⟨h'.1,fun v hv => ?_⟩
      exact ((show (x,v) ∈ twins l w E F from h v hv).resolve_right
        (fun a => hd h'.1 a.1)).2
    · refine Or.inr ⟨h'.1,fun v hv => ?_⟩
      exact ((show (x,v) ∈ twins l w E F from h v hv).resolve_left
        (fun a => hd a.1 h'.1)).2
  · rintro (⟨a,b⟩|⟨a,b⟩) v hv
    · exact Or.inl ⟨a,b v hv⟩
    · exact Or.inr ⟨a,b v hv⟩

lemma atomless : NullSingletonClass (volume : Measure UnitAddCircle) := by
  constructor
  intro x
  rw [Measure.addHaar_singleton]
  by_contra h
  have hu : (univ : Set UnitAddCircle).Infinite := by
    refine Set.Infinite.mono (subset_univ _) ((Set.Ioo_infinite (show (0:ℝ) < 1 from zero_lt_one)).image
      (f := angle) ?_)
    rintro a ⟨ha,hb⟩ b ⟨hc,hd⟩ e
    exact angle_inj (by linarith) (by linarith) e
  exact (measure_ne_top volume univ) (hu.meas_eq_top
    ⟨_,h,fun y _ => (Measure.addHaar_singleton _ y).ge⟩)

lemma half_width [regime : Policy] (V : Prices) {E F : Set X}
    (he : IsOpen E) (hf : IsOpen F) {w : ℝ} (hw : 2*w ≤ 1) :
    T.withLetter.gain V (twins 0 (2*w) E F) ≤
    2 * T.withLetter.gain V (twins 0 w E F) := by
  apply le_of_tendsto_of_tendsto (T.withLetter.limit V (twins_open he hf _ _))
    ((T.withLetter.limit V (twins_open he hf _ _)).const_mul _)
  refine Eventually.of_forall fun n => ?_
  let B := T.block n
  let R := Box.letter ⊠ᵇ B
  change V.share R _ ≤ 2 * V.share R _
  apply V.halves (T.withLetter.inner_open (twins_open he hf _ _) _).measurableSet
    (T.withLetter.inner_open (twins_open he hf _ _) _).measurableSet ((-angle w,0) : R)
  rw [twins_inner _ _ _ _ _ hw,twins_inner _ _ _ _ _ (show w ≤ 1 by linarith)]
  apply measure_mono_null (t := ({angle w,angle (1+w)} : Set UnitAddCircle) ×ˢ (univ : Set B))
  · rintro ⟨x,y⟩ ⟨h,h'⟩
    refine ⟨?_,mem_univ _⟩
    rcases h with ⟨⟨r,⟨a,b⟩,c⟩,d⟩|⟨⟨r,⟨a,b⟩,c⟩,d⟩
    · change angle r = x at c
      rcases lt_trichotomy r w with hr|hr|hr
      · exact False.elim (h' (Or.inl (Or.inl ⟨⟨r,⟨a,by linarith⟩,c⟩,d⟩)))
      · exact Or.inl (by rw [←hr,←c])
      · apply False.elim
        apply h'
        right
        exact Or.inl ⟨⟨r-w,⟨by linarith,by linarith⟩,by
          change angle (r-w)=x + -angle w
          rw [map_sub,c,sub_eq_add_neg]⟩,by simpa using d⟩
    · change angle r = x at c
      rcases lt_trichotomy r (1+w) with hr|hr|hr
      · exact False.elim (h' (Or.inl (Or.inr ⟨⟨r,⟨a,by linarith⟩,c⟩,d⟩)))
      · exact Or.inr (by rw [←hr,←c]; rfl)
      · apply False.elim
        apply h'
        right
        exact Or.inr ⟨⟨r-w,⟨by linarith,by linarith⟩,by
          change angle (r-w)=x + -angle w
          rw [map_sub,c,sub_eq_add_neg]⟩,by simpa using d⟩
  · let _ := atomless
    change (volume.prod volume) _ = 0
    rw [Measure.prod_prod,((finite_singleton (angle (1+w))).insert (angle w)).measure_zero (μ := volume),zero_mul]

end Budget
end
end Shannon
