module

public import Shannon.Start

@[expose] public section

/-!
# Iteration of the integral inequality

A finite mixture suffices at each stage. The polynomial bounds need
hold only off a finite set of initial states. These exceptions stay
finite under the affine drift. On reading a letter the score is
constant or strictly linear, so the same assertion suffices there.
-/

namespace Shannon.Probe
noncomputable section
open Tests Set MeasureTheory Alphabet Filter Finset
open scoped Classical
variable [regime : Policy] {V : Prices} {e δ : ℝ}

structure Mix (V : Prices) where
  I : Type
  [finite : Fintype I]
  p : I → Probe V
  w : I → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

attribute [instance] Mix.finite

def nil (V : Prices) : Probe V where
  base := interval 0
  op := by rw [interval_support]; exact band_open _ _
  pos := (by norm_num : (0:ℝ) < 1/2).trans_le (V.interval_lower le_rfl)
  sets _ := ∅
  opens _ := isOpen_empty
  sub _ _ h := False.elim h
  mixed _ h := False.elim h

omit regime in
lemma cof_ae {p : ℝ → Prop} (h : ∀ᶠ x in cofinite, p x) :
    ∀ᵐ x ∂(volume : Measure ℝ), p x :=
  ae_iff.mpr ((eventually_cofinite.mp h).measure_zero volume)

omit regime in
lemma cof_ne (t : ℝ) : ∀ᶠ x in cofinite, x ≠ t := by simp [eventually_cofinite]

namespace Mix

variable (M : Mix V)

def value (b : Bool) (t : ℝ) := ∑ i, M.w i * (M.p i).earn b t

lemma vnonneg (b t) : 0 ≤ M.value b t :=
  sum_nonneg fun i _ => mul_nonneg (M.nonneg i) ((M.p i).bounds _ _).1

def Good (δ : ℝ) :=
  ∀ b, ∀ᶠ s in cofinite, profile b s - δ ≤ M.value b s

def first (V : Prices) : Mix V where
  I := Unit
  p _ := nil V
  w _ := 1
  nonneg _ := zero_le_one
  total := by simp

lemma good_first (V : Prices) : (first V).Good 10 := by
  intro b
  exact Eventually.of_forall fun x => (sub_nonpos.mpr ((le_abs_self _).trans
    (profile_bound b x))).trans ((first V).vnonneg b x)

abbrev join (N : Mix V) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Mix V where
  I := M.I ⊕ N.I
  p := Sum.elim M.p N.p
  w := Sum.elim (fun i => M.w i * x / (x+y)) (fun j => N.w j * y / (x+y))
  nonneg := by
    rintro (i|j)
    · exact div_nonneg (mul_nonneg (M.nonneg i) hx.le) (by positivity)
    exact div_nonneg (mul_nonneg (N.nonneg j) hy.le) (by positivity)
  total := by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      ← sum_div,← sum_mul,M.total,N.total]
    field_simp

lemma join_val (N : Mix V) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (b t) :
    (M.join N hx hy).value b t * (x+y) = M.value b t * x + N.value b t * y := by
  simp only [value,join,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rw [add_mul,sum_mul,sum_mul,sum_mul,sum_mul]
  congr 1 <;> apply sum_congr rfl <;> intros <;> field_simp

def map (f : Probe V → Probe V) : Mix V := { M with p := f ∘ M.p }

lemma stop_val {b s} (h : stay b s) : (M.map stop).value b s = M.value b s :=
  sum_congr rfl fun i _ => congrArg (M.w i * ·) ((M.p i).stayed b h)

lemma stop_win {b s} (h : win b s) : (M.map stop).value b s = 1 := by
  rw [← M.total]
  exact sum_congr rfl fun i _ => (congrArg (M.w i * ·) ((M.p i).stopped b h)).trans (mul_one _)

omit regime in
lemma cofinite_next (he : 0 < e) {p : ℝ → Prop} (h : ∀ᶠ x in cofinite, p x)
    {s : ℝ} (hs : p s) (b : Bool) : ∀ᶠ x in cofinite, p (next e b s x) := by
  let f := fun x => s - (3 - 2*(1-x)/e)
  have hf : Function.Injective f := by
    intro x y eq
    unfold f at eq
    field_simp at eq
    linarith
  have hg : Function.Injective (fun x => f (x+1)) := fun _ _ eq => add_right_cancel (hf eq)
  filter_upwards [hf.tendsto_cofinite.eventually h,hg.tendsto_cofinite.eventually h]
    with x hx hx'
  unfold next score
  rcases le_total 0 (3 - 2*(1-v b x)/e) with ha|ha
  · rw [max_eq_right ha]; unfold v; split <;> assumption
  rw [max_eq_left ha,sub_zero]; exact hs

lemma payment_bound (he : 0 < e) (hs : e ≤ 0.4) (b : Bool) (s : ℝ)
    (hg : M.Good δ) (ht : profile b s - δ ≤ M.value b s) :
    payment e δ b s ≤ 2 * V.val (interval e) *
      (M.map (fun P => P.read (peaked e) he hs)).value b s := by
  rw [← average δ b s he hs,intervalIntegral.integral_of_le (by linarith),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  let f (i : M.I) (x : ℝ) := M.w i * (M.p i).charge (peaked e) e b s x
  have hfi (i : M.I) (_ : i ∈ Finset.univ) : IntegrableOn (f i) (Ioo (-e) 1) :=
    ((M.p i).charge_int (peaked e) e b s).const_mul _
  have hi : IntegrableOn (test e δ b s) (Ioo (-e) 1) :=
    (test_int δ b s e _ _).1.mono_set Set.Ioo_subset_Ioc_self
  have h : (test e δ b s) ≤ᵐ[volume.restrict (Ioo (-e) 1)] (fun x => ∑ i, f i x) := by
    filter_upwards [ae_restrict_of_ae (cof_ae (cofinite_next he (hg b) ht b)),
      ae_restrict_of_ae (cof_ae (cof_ne 0)),ae_restrict_of_ae (cof_ae (cof_ne e)),
      ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx h₀ h₁ h₂
    have ha : legal e b x ↔ allow e b x := by
      cases b <;> simp only [legal,allow,ite_true,Bool.false_eq_true,ite_false,Set.mem_Ioo] at *
        <;> grind
    by_cases h : allow e b x
    · simpa only [f,charge,remain,peaked,next,test,ite_eq_left h,ite_eq_left (ha.mpr h),value] using hx
    simp [f,charge,test,h,mt ha.mp h]
  apply le_trans (integral_mono_ae hi (integrable_finsetSum _ hfi) h)
  rw [integral_finsetSum _ hfi, value, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  unfold f
  rw [integral_const_mul,mul_left_comm (2 * _)]
  exact mul_le_mul_of_nonneg_left ((M.p i).read_earn (peaked e) he hs b s) (M.nonneg i)

theorem improve (he : 0 < e) (hs : e ≤ 0.4)
    (hu : 2 * V.val (interval e) ≤ 1 + 0.091*e) (hg : M.Good δ) (hd : 0 ≤ δ) :
    ∃ N : Mix V, N.Good (δ * shrink e) := by
  let R := M.map (fun P => P.read (peaked e) he hs)
  let D := M.map advance
  have hx : 0 < 1000000000*e := by positivity
  have hy : 0 < 1 + 0.091*e := by positivity
  let L := D.join R hx hy
  refine ⟨L.map stop,?_⟩
  intro b
  have hinj : Function.Injective (fun s => s + drift s) := by
    intro u v eq
    unfold drift at eq
    linarith
  filter_upwards [hg b,hinj.tendsto_cofinite.eventually (hg b),cof_ne 0,cof_ne (count b)]
    with s hv hv' hs₀ hs₁
  by_cases h : stay b s
  · rw [stop_val L h]
    apply le_of_mul_le_mul_right _ (add_pos hx hy)
    rw [show 1000000000*e + (1+0.091*e) = 1+1000000000*e+0.091*e by ring]
    have h₁ := improvement he (show active b s from ⟨h.1.le,h.2⟩) δ
    have h₂ := (M.payment_bound he hs b s hg hv).trans
      (mul_le_mul_of_nonneg_right hu (R.vnonneg b s))
    change profile b (s + drift s) - δ ≤ D.value b s at hv'
    have h₃ := D.join_val R hx hy b s
    change L.value b s * _ = _ at h₃
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right hv' hx.le]
  have hsh : 0 ≤ δ * shrink e := by unfold shrink; positivity
  by_cases hw : win b s
  · rw [stop_win L hw]
    apply (sub_le_self _ hsh).trans
    cases b
    · rw [after false (by norm_num [win,count] at *; linarith)]; exact le_rfl
    rw [before true hw]; exact le_rfl
  apply le_trans _ ((L.map stop).vnonneg b s)
  cases b
  · have hl : s < 0 := by simp [win,stay,count] at hw h hs₁; grind
    rw [before false hl]
    exact sub_nonpos.mpr hsh
  have hl : (count true : ℝ) ≤ s := by simp [win,stay,count] at hw h ⊢; grind
  rw [after true hl]
  exact sub_nonpos.mpr hsh

end Mix
end
end Shannon.Probe
