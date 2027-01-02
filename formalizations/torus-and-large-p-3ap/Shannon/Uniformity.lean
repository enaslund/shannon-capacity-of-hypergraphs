module

public import Shannon.Halves

@[expose] public section

/-! # Uniform lower estimates for nearby sections -/

namespace Shannon
noncomputable section
open MeasureTheory Filter Topology Set Alphabet

variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [CompactSpace X]

namespace Budget
variable (T : Budget X) [regime : Policy] (V : Prices)

lemma step_le {K : Set X} (hk : IsOpen K) (n) : T.step V K n ≤ T.gain V K :=
  ge_of_tendsto (T.limit V hk) ((eventually_ge_atTop n).mono
    fun _ h => T.grows_step V hk h)

lemma above {K : Set X} (hk : IsOpen K) {r : ℝ} (h : r < T.gain V K) :
    ∃ D ⊆ K, IsCompact D ∧ ∀ U : Set X, IsOpen U → D ⊆ U → r < T.gain V U := by
  obtain ⟨n,hn⟩ := ((T.limit V hk).eventually (lt_mem_nhds h)).exists
  have hv := (T.block n).pos V
  change r < V.pay _ (T.inner K n) / V.val (T.block n).A at hn
  rw [lt_div_iff₀ hv] at hn
  obtain ⟨D,hd,hc,he⟩ := V.pay_compact (T.inner_open hk n).measurableSet (sub_pos.mpr hn)
  rw [sub_sub_cancel] at he
  refine ⟨T.proj n ⁻¹' D,fun _ h => T.inner_mem (hd h),
    (hc.isClosed.preimage (T.cont n)).isCompact,fun U hu hs => ?_⟩
  apply lt_of_lt_of_le _ (T.step_le V hu n)
  rw [step,Prices.share,lt_div_iff₀ hv]
  exact he.trans_le (V.pay_mono hc.measurableSet (T.inner_open hu n).measurableSet
    (by rintro _ h x rfl; exact hs h))

lemma lower {Y : Type} [TopologicalSpace Y] {K : Set (Y × X)} (hk : IsOpen K) :
    LowerSemicontinuous (fun y => T.gain V (Prod.mk y ⁻¹' K)) := by
  intro y r hr
  obtain ⟨D,hd,hc,he⟩ := T.above V (hk.preimage
    (continuous_const (y := y) |>.prodMk continuous_id)) hr
  obtain ⟨u,v,hu,_,hy,hv,h⟩ := generalized_tube_lemma isCompact_singleton hc hk
    (by rintro ⟨z,x⟩ ⟨rfl,hx⟩; exact hd hx)
  exact (hu.eventually_mem (hy (mem_singleton _))).mono fun _ hz =>
    he _ (hk.preimage (continuous_const.prodMk continuous_id)) fun _ hx => h ⟨hz,hv hx⟩

def both (E F : Set X) : ℝ :=
  4 * V.val full * T.withLetter.gain V (twins 0 (1/2) E F)

lemma both_bounds {E F : Set X} (he : IsOpen E) (hf : IsOpen F) :
    T.both V E F ∈ Icc (0:ℝ) (4*V.val full) := by
  have hr : 0 < V.val full := Box.letter.pos V
  have h := T.withLetter.bounds V (twins_open he hf 0 (1/2))
  exact ⟨mul_nonneg (by positivity) h.1,mul_le_of_le_one_right (by positivity) h.2⟩

lemma both_mono {E F A B : Set X} (he : IsOpen E) (hf : IsOpen F)
    (ha : IsOpen A) (hb : IsOpen B) (h₁ : E ⊆ A) (h₂ : F ⊆ B) :
    T.both V E F ≤ T.both V A B := by
  have hr : 0 < V.val full := Box.letter.pos V
  exact mul_le_mul_of_nonneg_left (T.withLetter.mono V (twins_open he hf _ _)
    (twins_open ha hb _ _) (union_subset_union (Set.prod_mono_right h₁)
      (Set.prod_mono_right h₂))) (by positivity)

lemma both_lower {Y : Type} [TopologicalSpace Y] {E F : Set (Y × X)}
    (he : IsOpen E) (hf : IsOpen F) :
    LowerSemicontinuous (fun y => T.both V (Prod.mk y ⁻¹' E) (Prod.mk y ⁻¹' F)) := by
  have hr : 0 < V.val full := Box.letter.pos V
  let D := {p : Y × UnitAddCircle × X |
    p.2 ∈ twins 0 (1/2) (Prod.mk p.1 ⁻¹' E) (Prod.mk p.1 ⁻¹' F)}
  have hd : IsOpen D := by
    have h (l : ℝ) (A : Set (Y × X)) (a : IsOpen A) :
        IsOpen {p : Y × UnitAddCircle × X | p.2 ∈ band l (l+1/2) ×ˢ (Prod.mk p.1 ⁻¹' A)} :=
      ((band_open _ _).preimage continuous_snd.fst).inter
        (a.preimage (continuous_fst.prodMk continuous_snd.snd))
    exact (h 0 E he).union (h (0+1) F hf)
  intro y r h
  have hp : 0 < 4*V.val full := by positivity
  exact ((T.withLetter.lower V hd y _ ((div_lt_iff₀' hp).mpr h))).mono fun _ ht =>
    (div_lt_iff₀' hp).mp ht

lemma both_width {E F : Set X} (he : IsOpen E) (hf : IsOpen F) (n : ℕ) :
    ((2:ℝ)^(n+1))⁻¹ * T.both V E F ≤ 2*V.val full *
      T.withLetter.gain V (twins 0 ((2:ℝ)^(n+1))⁻¹ E F) := by
  have hr : 0 < V.val full := Box.letter.pos V
  induction n with
  | zero => unfold both; norm_num; ring_nf; exact le_rfl
  | succ n ih =>
    let w := ((2:ℝ)^(n+1+1))⁻¹
    have eq : ((2:ℝ)^(n+1))⁻¹=2*w := by unfold w; rw [pow_succ _ (n+1)]; field_simp
    rw [eq] at ih
    have hl : 2*w ≤ 1 := by rw [←eq]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hh := T.half_width V he hf hl
    change w * _ ≤ 2*V.val full * T.withLetter.gain V (twins 0 w E F)
    linarith only [ih,mul_le_mul_of_nonneg_left hh hr.le]

lemma twins_shift [IsTopologicalAddGroup X] {E F : Set X} (he : IsOpen E) (hf : IsOpen F) (l w : ℝ) :
    T.withLetter.gain V (twins 0 w E F) ≤ T.withLetter.gain V (twins l w E F) := by
  have hm := T.withLetter.affine V (a := 1) (w := 0) (by norm_num)
    (-angle l,0) (twins_open he hf 0 w)
  apply le_trans hm
  apply T.withLetter.mono V ((twins_open he hf _ _).preimage (by fun_prop)) (twins_open he hf _ _)
  rintro ⟨x,y⟩ h
  have e : (x-angle l,y) ∈ twins 0 w E F := by simpa [sub_eq_add_neg] using h
  rcases e with ⟨⟨r,⟨a,b⟩,h⟩,d⟩|⟨⟨r,⟨a,b⟩,h⟩,d⟩
  · exact Or.inl ⟨⟨r+l,⟨by linarith,by linarith⟩,by
      change angle r = x - angle l at h; rw [map_add,h,sub_add_cancel]⟩,d⟩
  · exact Or.inr ⟨⟨r+l,⟨by linarith,by linarith⟩,by
      change angle r = x - angle l at h; rw [map_add,h,sub_add_cancel]⟩,d⟩

end Budget
end
end Shannon
