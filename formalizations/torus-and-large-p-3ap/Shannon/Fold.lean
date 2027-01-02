module

public import Shannon.Uniformity

@[expose] public section

/-!
# Integral inequality for a doubled reading

Use dyadic cells. In each cell count the pairs of suffixes which work
throughout a neighbourhood containing that cell. The lower semicontinuity
of the price suffices to recover the full two sections in the limit.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory Filter Topology Alphabet intervalIntegral

namespace Budget
variable {X : Type} [TopologicalSpace X]

def thick (K : Set (UnitAddCircle × X)) (d : ℝ) : Set ((ℝ × ℝ) × X) :=
  {x | ∀ u ∈ Icc (-1:ℝ) 1, (angle (x.1.2 + u*x.1.1 + d),x.2) ∈ K}

lemma thick_open {K : Set (UnitAddCircle × X)} (hk : IsOpen K) (d : ℝ) :
    IsOpen (thick K d) := by
  let f : ((ℝ × ℝ) × X) × Icc (-1:ℝ) 1 → UnitAddCircle × X :=
    fun x => (angle (x.1.1.2 + x.2.val*x.1.1.1 + d),x.1.2)
  have hf : Continuous f := by unfold f; fun_prop
  convert (isClosedMap_fst_of_compactSpace _ (hk.isClosed_compl.preimage hf)).isOpen_compl using 1
  ext z
  simp [thick,f]

variable [AddCommGroup X] [CompactSpace X] (T : Budget X) [regime : Policy] (V : Prices)

def uniform (K : Set (UnitAddCircle × X)) (t : ℝ × ℝ) :=
  T.both V (Prod.mk t ⁻¹' thick K 0) (Prod.mk t ⁻¹' thick K 1)

lemma uniform_lower {K : Set (UnitAddCircle × X)} (hk : IsOpen K) :
    LowerSemicontinuous (T.uniform V K) :=
  T.both_lower V (thick_open hk 0) (thick_open hk 1)

lemma uniform_bounds {K : Set (UnitAddCircle × X)} (hk : IsOpen K) (t : ℝ × ℝ) :
    T.uniform V K t ∈ Icc (0:ℝ) (4*V.val full) :=
  T.both_bounds V ((thick_open hk 0).preimage (continuous_const.prodMk continuous_id))
    ((thick_open hk 1).preimage (continuous_const.prodMk continuous_id))

omit [CompactSpace X] in
lemma uniform_zero (K : Set (UnitAddCircle × X)) (t : ℝ) :
    T.uniform V K (0,t) =
      T.both V (Prod.mk (angle t) ⁻¹' K) (Prod.mk (angle (t+1)) ⁻¹' K) := by
  have e (d) : (Prod.mk (0,t) ⁻¹' thick K d) = (Prod.mk (angle (t+d)) ⁻¹' K) := by
    ext y
    refine ⟨fun h => by simpa using h 0 (by norm_num : (0:ℝ) ∈ Icc (-1) 1),?_⟩
    exact fun h u _ => by simpa using h
  rw [uniform,e,e,add_zero]

lemma uniform_lim {K : Set (UnitAddCircle × X)} (hk : IsOpen K) (t : ℝ) :
    Tendsto (fun n : ℕ => T.uniform V K (((2:ℝ)^(n+1))⁻¹,t))
      atTop (𝓝 (T.uniform V K (0,t))) := by
  have hh : Tendsto (fun n : ℕ => (((2:ℝ)^(n+1))⁻¹,t)) atTop (𝓝 ((0:ℝ),t)) := by
    apply Tendsto.prodMk_nhds _ tendsto_const_nhds
    simp_rw [← inv_pow]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num :
      (2:ℝ)⁻¹ < 1)).comp (tendsto_add_atTop_nat 1)
  apply tendsto_order.mpr
  refine ⟨fun a h => hh.eventually (T.uniform_lower V hk _ _ h),?_⟩
  intro b hb
  refine Eventually.of_forall fun n => lt_of_le_of_lt ?_ hb
  have ho (d : ℝ) (p : ℝ × ℝ) : IsOpen (Prod.mk p ⁻¹' thick K d) :=
    (thick_open hk d).preimage (continuous_const.prodMk continuous_id)
  have hs (d w : ℝ) : Prod.mk (w,t) ⁻¹' thick K d ⊆ Prod.mk (0,t) ⁻¹' thick K d :=
    fun x hx u _ => by simpa using hx 0 (by norm_num : (0:ℝ) ∈ Icc (-1) 1)
  exact T.both_mono V (ho _ _) (ho _ _) (ho _ _) (ho _ _) (hs _ _) (hs _ _)

lemma uniform_integrable {K : Set (UnitAddCircle × X)} (hk : IsOpen K)
    (w l u : ℝ) : IntervalIntegrable (fun x => T.uniform V K (w,x)) volume l u := by
  rw [intervalIntegrable_iff,uIoc]
  exact Integrable.of_bound ((T.uniform_lower V hk).measurable.comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable (4*V.val full)
    (Eventually.of_forall fun x => (Real.norm_of_nonneg (T.uniform_bounds V hk (w,x)).1).le.trans
      (T.uniform_bounds V hk _).2)

lemma uniform_tendsto {K : Set (UnitAddCircle × X)} (hk : IsOpen K) (l : ℝ) :
    Tendsto (fun n : ℕ => ∫ x in l..l+1, T.uniform V K (((2:ℝ)^(n+1))⁻¹,x)) atTop
      (𝓝 (∫ x in l..l+1, T.uniform V K (0,x))) := by
  simp_rw [integral_of_le (show l ≤ l+1 by linarith)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 4*V.val full)
    (fun n => ((T.uniform_integrable V hk _ _ _).1.aestronglyMeasurable))
    (integrable_const _) ?_ (Eventually.of_forall (T.uniform_lim V hk))
  exact fun _ => Eventually.of_forall fun x =>
    (Real.norm_of_nonneg (T.uniform_bounds V hk _).1).le.trans (T.uniform_bounds V hk _).2

variable [IsTopologicalAddGroup X]

def window (K : Set (UnitAddCircle × X)) (c w : ℝ) :=
  K ∩ twins c w univ univ

omit [AddCommGroup X] [CompactSpace X] regime [IsTopologicalAddGroup X] in
lemma window_open {K : Set (UnitAddCircle × X)} (hk : IsOpen K) (c w : ℝ) :
    IsOpen (window K c w) := hk.inter (twins_open isOpen_univ isOpen_univ _ _)

lemma window_bound {K : Set (UnitAddCircle × X)} (hk : IsOpen K) (c : ℝ) (n : ℕ) :
    let w := ((2:ℝ)^(n+1))⁻¹
    (∫ x in c..c+w, T.uniform V K (w,x)) ≤ 2 * V.val full *
      T.withLetter.gain V (window K c w) := by
  intro w
  have hw : 0 < w := by unfold w; positivity
  have hr : 0 < V.val full := Box.letter.pos V
  let C := 2 * V.val full * T.withLetter.gain V (window K c w)
  have h : (∫ _x in c..c+w, C/w) = C := by
    rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,mul_div_cancel₀ _ hw.ne']
  apply le_trans _ h.le
  apply integral_mono_on_of_le_Ioo (by linarith) (T.uniform_integrable V hk _ _ _)
    intervalIntegrable_const
  intro t ht
  let D (d : ℝ) := Prod.mk (w,t) ⁻¹' thick K d
  have hd (d) : IsOpen (D d) := (thick_open hk _).preimage (continuous_const.prodMk continuous_id)
  have ha {u : ℝ} (hu : u ∈ Ioo c (c+w)) {x d} (hx : x ∈ D d) :
      (angle (u+d),x) ∈ K := by
    have hp : (u-t)/w ∈ Icc (-1:ℝ) 1 :=
      ⟨(le_div_iff₀ hw).mpr (by linarith [hu.1,ht.2]),
        (div_le_iff₀ hw).mpr (by linarith [hu.2,ht.1])⟩
    have hb := hx _ hp
    change (angle (t+(u-t)/w*w+d),x) ∈ K at hb
    rwa [div_mul_cancel₀ _ hw.ne',add_sub_cancel] at hb
  rw [le_div_iff₀' hw]
  refine le_trans (T.both_width V (hd 0) (hd 1) n) ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (T.twins_shift V (hd 0) (hd 1) c w)
  apply T.withLetter.mono V (twins_open (hd 0) (hd 1) _ _) (window_open hk c w)
  rintro ⟨x,y⟩ (⟨⟨u,hu,h⟩,hy⟩|⟨⟨u,hu,h⟩,hy⟩)
  · refine ⟨?_,.inl ⟨⟨u,hu,h⟩,mem_univ _⟩⟩
    have h' := ha hu hy
    simpa [h] using h'
  · refine ⟨?_,.inr ⟨⟨u,hu,h⟩,mem_univ _⟩⟩
    have h' := ha (u := u-1) ⟨by linarith [hu.1],by linarith [hu.2]⟩ hy
    rw [sub_add_cancel] at h'
    simpa [h] using h'

/-- Count both possible physical letters, under a common doubled reading. -/
theorem folded {K : Set (UnitAddCircle × X)} (hk : IsOpen K)
    (g : UnitAddCircle → ℝ) (hg : Measurable g) (l : ℝ)
    (hc : ∀ x y z, inside K x y z → 2*g y.1 ≤ g x.1 + g z.1)
    (hv : ∀ t ∈ Ioo l (l+1), g (angle t) = 2*(t-l) ∧ g (angle (t+1)) = 2*(t-l)) :
    (∫ t in l..l+1, T.both V (Prod.mk (angle t) ⁻¹' K) (Prod.mk (angle (t+1)) ⁻¹' K)) ≤
    2 * V.val full * T.withLetter.gain V K := by
  simp_rw [← T.uniform_zero V]
  apply le_of_tendsto (T.uniform_tendsto V hk l)
  refine Eventually.of_forall fun n => ?_
  let N : ℕ := 2^(n+1)
  let w := ((2:ℝ)^(n+1))⁻¹
  let a := fun i : ℕ => l+i*w
  let P := fun i : Fin N => Ioo (2*(a i-l)) (2*(a i+w-l))
  let E := fun i : Fin N => window K (a i) w
  have hr : 0 < V.val full := Box.letter.pos V
  have hw : 0 < w := by unfold w; positivity
  have ha : a N=l+1 := by simp [a,N,w]
  have hstep (i) : a (i+1) = a i+w := by unfold a; push_cast; ring
  have hmono : Monotone a := fun i j h => add_le_add_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hw.le) _
  have hl (i : Fin N) : l ≤ a i ∧ a i+w ≤ l+1 :=
    ⟨by simpa [a] using hmono (Nat.zero_le i.val),by
      rw [←hstep,←ha]; exact hmono i.isLt⟩
  have hd : Pairwise (Function.onFun Disjoint P) := by
    intro i j h
    apply disjoint_left.mpr
    rintro t ⟨a,b⟩ ⟨c,d⟩
    rcases lt_or_gt_of_ne h with h|h
    · have e := hmono (show i.val+1 ≤ j.val from h)
      rw [hstep] at e
      linarith
    · have e := hmono (show j.val+1 ≤ i.val from h)
      rw [hstep] at e
      linarith
  have hs (i) : E i ⊆ K := inter_subset_left
  have hh (i) (x) (h : x ∈ E i) : g x.1 ∈ P i := by
    obtain ⟨u,v⟩ := hl i
    rcases h.2 with ⟨⟨t,⟨b,c⟩,d⟩,_⟩|⟨⟨t,⟨b,c⟩,d⟩,_⟩
    · rw [←d,(hv _ ⟨by linarith,by linarith⟩).1]
      exact ⟨by linarith,by linarith⟩
    · have h' := (hv (t-1) ⟨by linarith,by linarith⟩).2
      rw [sub_add_cancel,d] at h'
      rw [h']
      exact ⟨by linarith,by linarith⟩
  have hu := T.ordered_pieces V hk g hg hc hd (fun _ => window_open hk _ _) hs hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2*V.val full))
  have hsum := sum_integral_adjacent_intervals (n := N) (a := a)
    (fun k _ => T.uniform_integrable V hk w (a k) (a (k+1)))
  rw [ha,show a 0 = l by simp [a]] at hsum
  rw [←hsum,←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [hstep]
  exact T.window_bound V hk (a i) n

end Budget
end
end Shannon
