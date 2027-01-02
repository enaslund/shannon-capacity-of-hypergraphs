module

public import Shannon.TorusInterval

@[expose] public section

/-!
# Normalized prices of boxes

The ambient alphabets here are finite products of circles. Normalize
every price by the price of the whole product. Thus a coordinate
left completely unrestricted contributes a factor of one.
-/

namespace Shannon
noncomputable section
open MeasureTheory Alphabet Set TopologicalSpace

structure Box where
  A : Alphabet
  [top : TopologicalSpace A]
  [compact : CompactSpace A]
  [t2 : T2Space A]
  [second : SecondCountableTopology A]
  [borel : BorelSpace A]
  [grp : IsTopologicalAddGroup A]
  [haar : (volume : Measure A).IsAddHaarMeasure]
  [div : DivisibleBy A ℤ]
  whole : A.support = univ
  pos : ∀ [Policy] (V : Prices), 0 < V.val A

attribute [instance] Box.top Box.compact Box.t2 Box.second Box.borel Box.grp Box.haar Box.div
instance : CoeSort Box Type := ⟨fun B => B.A.Space⟩

namespace Box

abbrev letter : Box where
  A := full
  whole := rfl
  pos := by
    intro r V
    have h : V.val (interval 0) ≤ V.val full := by
      conv_rhs => rw [← V.pay_full full]
      exact V.pay_mono (band_open _ _).measurableSet MeasurableSet.univ (subset_univ _)
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ((V.interval_lower le_rfl).trans h)

abbrev prod (B C : Box) : Box where
  A := B.A ⊗ₐ C.A
  haar := inferInstanceAs (((volume : Measure B).prod (volume : Measure C)).IsAddHaarMeasure)
  whole := by
    change B.A.support ×ˢ C.A.support = univ
    rw [B.whole,C.whole,univ_prod_univ]
  pos := fun V => by rw [V.prod]; exact mul_pos (B.pos V) (C.pos V)

infixr:64 " ⊠ᵇ " => Shannon.Box.prod

variable {B C D : Box}

def Rearrange (B C : Box) (f : B → C) :=
  MeasurePreserving f ∧ Function.Injective f ∧ ∀ x y, f (x+y) = f x + f y

lemma Rearrange.id (B : Box) : B.Rearrange B id :=
  ⟨MeasurePreserving.id _,Function.injective_id,fun _ _ => rfl⟩

lemma Rearrange.prod {B' C' : Box} {f : B → B'} {g : C → C'}
    (hf : Rearrange B B' f) (hg : Rearrange C C' g) :
    Rearrange (B ⊠ᵇ C) (B' ⊠ᵇ C') (Prod.map f g) :=
  ⟨hf.1.prod hg.1,hf.2.1.prodMap hg.2.1,
    fun _ _ => Prod.ext (hf.2.2 _ _) (hg.2.2 _ _)⟩

lemma Rearrange.comp {f : B → C} {g : C → D} (hg : Rearrange C D g) (hf : Rearrange B C f) :
    Rearrange B D (g ∘ f) :=
  ⟨hg.1.comp hf.1,hg.2.1.comp hf.2.1,fun _ _ => by simp only [Function.comp_apply,hf.2.2,hg.2.2]⟩

lemma Rearrange.swap (B C : Box) : Rearrange (B ⊠ᵇ C) (C ⊠ᵇ B) Prod.swap :=
  ⟨Measure.measurePreserving_swap,Prod.swap_injective,fun _ _ => rfl⟩

lemma Rearrange.assoc (B C D : Box) : Rearrange ((B ⊠ᵇ C) ⊠ᵇ D) (B ⊠ᵇ C ⊠ᵇ D)
    (fun x => (x.1.1,x.1.2,x.2)) :=
  ⟨measurePreserving_prodAssoc _ _ _,MeasurableEquiv.prodAssoc.injective,fun _ _ => rfl⟩

lemma Rearrange.left (B C D : Box) : Rearrange (B ⊠ᵇ C ⊠ᵇ D) ((B ⊠ᵇ C) ⊠ᵇ D)
    (fun x => ((x.1,x.2.1),x.2.2)) :=
  ⟨(measurePreserving_prodAssoc _ _ _).symm MeasurableEquiv.prodAssoc,
    MeasurableEquiv.prodAssoc.symm.injective,fun _ _ => rfl⟩

end Box

namespace Prices
variable [regime : Policy] (V : Prices) {B C : Box}

def share (B : Box) (K : Set B) := V.pay B.A K / V.val B.A

lemma share_pos (B : Box) (K : Set B) : 0 ≤ V.share B K :=
  div_nonneg (V.pay_nonneg _ _) (B.pos V).le

lemma share_all (B : Box) : V.share B univ = 1 := by
  rw [share,← B.whole,pay_full,div_self (B.pos V).ne']

lemma share_mono {K L : Set B} (hk : MeasurableSet K) (hl : MeasurableSet L)
    (h : K ⊆ L) : V.share B K ≤ V.share B L :=
  div_le_div_of_nonneg_right (V.pay_mono hk hl h) (B.pos V).le

lemma share_one {K : Set B} (hk : MeasurableSet K) : V.share B K ≤ 1 :=
  (V.share_mono hk MeasurableSet.univ (subset_univ _)).trans_eq (V.share_all B)

lemma share_prod {K : Set B} {L : Set C} (hk : MeasurableSet K) (hl : MeasurableSet L) :
    V.share (B ⊠ᵇ C) (K ×ˢ L) = V.share B K * V.share C L := by
  change V.pay (B.A ⊗ₐ C.A) _ / V.val (B.A ⊗ₐ C.A) = _
  rw [V.pay_prod hk hl,V.prod,share,share,div_mul_div_comm]

lemma pay_move {K : Set B} {L : Set C} (hk : MeasurableSet K) (hl : MeasurableSet L)
    {f : B → C} (hf : Box.Rearrange B C f) (hs : f ⁻¹' L ⊆ K) :
    V.pay C.A L ≤ V.pay B.A K := by
  apply V.mono
  intro A
  apply Alphabet.move (A := C.A.cut L ⊗ₐ A) (B := B.A.cut K ⊗ₐ A)
    (f := Prod.map f id) (hf.1.prod (MeasurePreserving.id _))
    (hf.2.1.prodMap Function.injective_id) (fun _ _ => Prod.ext (hf.2.2 _ _) rfl)
  intro x hx
  have h : f x.1 ∈ (C.A.cut L).support := hx.1
  rw [cut_support hl] at h
  exact ⟨by rw [cut_support hk]; exact hs h,hx.2⟩

lemma value_affine {K : Set B} (hk : MeasurableSet K) (f : B →+ B)
    (hf : MeasurePreserving f) {w : ℕ}
    (hw : ∀ x y, f x = f y → (2^w : ℕ) • x = (2^w : ℕ) • y) (t : B) (A : Alphabet) :
    (B.A.cut K ⊗ₐ A).value ≤ (B.A.cut ((fun x => f x + t) ⁻¹' K) ⊗ₐ A).value := by
  have hm (s : B) : MeasurePreserving (fun x => f x + s) :=
    (measurePreserving_add_right volume s).comp hf
  apply Alphabet.bound
  rintro k E ⟨he,h,s,hs⟩
  have hk₀ := multiplier_pos k
  let u := DivisibleBy.div t ((multiplier k) : ℤ)
  have hu : (multiplier k) • u = t := by
    rw [← natCast_zsmul]
    exact DivisibleBy.div_cancel t (by positivity)
  let g : B × A → B × A := Prod.map (fun x => f x + u) id
  have hg : MeasurePreserving g := (hm u).prod (MeasurePreserving.id _)
  rw [← hg.measureReal_preimage he.nullMeasurableSet]
  apply Alphabet.Accepts.le (A := B.A.cut ((fun x => f x + t) ⁻¹' K) ⊗ₐ A) (k := k)
  refine ⟨he.preimage hg.measurable,?_,w+s,?_⟩
  · intro x hx
    have he := h (g x) hx
    have hx' : (multiplier k) • (f x.1 + u) ∈ (B.A.cut K).support := he.1
    rw [cut_support hk,smul_add,hu,← map_nsmul] at hx'
    exact ⟨by rw [cut_support (hk.preimage (hm t).measurable)]; exact hx',he.2⟩
  have ha (x y : B × A) : g (x+y) - g 0 = (g x - g 0) + (g y - g 0) := by
    ext <;> simp [g]
  apply ((Tested.map hs hg.measurable ha).weaken (T := inside (g ⁻¹' E)) ?_).mono
  · intro x y z e
    have h₁ : (multiplier s) • (f x.1 + u) = (multiplier s) • (f y.1 + u) := congrArg Prod.fst e
    rw [smul_add,smul_add,add_left_inj,← map_nsmul,← map_nsmul] at h₁
    apply smul_of_dvd ((Nat.mul_dvd_mul (dyadic_dvd w) (dvd_refl _)).trans (multiplier_mul w s))
    rw [mul_smul,mul_smul]
    exact Prod.ext (hw _ _ h₁) (congrArg ((2^w : ℕ) • ·) (congrArg Prod.snd e))
  rintro x y z ⟨hx,hy,hz,e⟩
  exact ⟨hx,hy,hz,by
    ext
    · have h' : x.1 + z.1 = y.1 + y.1 := congrArg Prod.fst e
      simp only [g,Prod.fst_add,Prod.map_fst,add_add_add_comm _ u,← map_add,h']
    · exact (show x.2 + z.2 = y.2 + y.2 from congrArg Prod.snd e)⟩

/-- A dyadic affine change of representatives costs nothing. -/
lemma pay_affine {K : Set B} (hk : MeasurableSet K) (f : B →+ B)
    (hf : MeasurePreserving f) {w : ℕ}
    (hw : ∀ x y, f x = f y → (2^w : ℕ) • x = (2^w : ℕ) • y) (t : B) :
    V.pay B.A K ≤ V.pay B.A ((fun x => f x + t) ⁻¹' K) :=
  V.mono (value_affine hk f hf hw t)

end Prices
end
end Shannon
