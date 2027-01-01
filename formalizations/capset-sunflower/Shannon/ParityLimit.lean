module

public import Shannon.ParityStep
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-!
# A limiting block of small ordered positions

The normalized forward secants converge to one. Thus n ordered
positions with doubled mass proportional to 1/n have a prescribed
limiting cost. We use only convexity at zero.
-/

noncomputable section
namespace Shannon.Parity
open Tensor Target Six Filter
open scoped Topology

variable {T : Graph} (V : Global T)

def slope := EndpointLaws.slope (S V)
def width := (slope V)⁻¹

lemma slope_pos : 0 < slope V :=
  lt_of_lt_of_le (by norm_num) (endpointLaws V).slope_lower

lemma width_pos : 0 < width V := inv_pos.mpr (slope_pos V)

lemma width_bounds : 1 ≤ width V ∧ width V ≤ 2 := by
  rw [width, le_inv_comm₀ zero_lt_one (slope_pos V), inv_one,
    inv_le_comm₀ (slope_pos V) (by norm_num)]
  rw [← one_div]
  exact ⟨(endpointLaws V).slope_upper, (endpointLaws V).slope_lower⟩

lemma slope_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b + a / width V ≤ S V a b := by
  rw [width, div_inv_eq_mul, mul_comm]
  exact (endpointLaws V).sun_estimate a b ha hb

private lemma chord {u t : ℝ} (hu : 0 < u) (hut : u ≤ t) :
    (S V u 1 - 1) / u ≤ (S V t 1 - 1) / t := by
  have ht := hu.trans_le hut
  have h₀ : S V 0 1 ≤ 1 := by
    have h := ordered.upper V (w := ![(0 : ℝ), 1]) (by intro i; fin_cases i <;> norm_num)
    simpa [Fin.sum_univ_two, S] using h
  have hn := sub_nonneg.mpr ((div_le_one ht).mpr hut)
  have h : S V u 1 ≤ (u / t) * S V t 1 + (1 - u / t) * S V 0 1 := by
    apply ordered.mix V _ _ (div_pos hu ht).le hn
    · intro i
      fin_cases i <;> simp [div_mul_cancel₀ _ ht.ne']
    · intro i
      fin_cases i <;> simp [ht.le]
    · intro i
      fin_cases i <;> simp
  have h' := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₀ hn))
  rw [div_le_div_iff₀ hu ht]
  field_simp at h'
  linarith

private lemma secant {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < u n) :
    Tendsto (fun n => (S V (u n) 1 - 1) / u n) atTop (𝓝 (slope V)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hp] with n hn
    refine ha.trans_le ((le_div_iff₀ hn).mpr ?_)
    linarith only [show 1 + slope V * u n ≤ S V (u n) 1 from
      (endpointLaws V).sun_estimate _ _ hn.le zero_le_one]
  · intro a ha
    obtain ⟨_, ⟨t, ht, rfl⟩, e⟩ := exists_lt_of_csInf_lt
      (show (EndpointLaws.slopes (S V)).Nonempty from ⟨_, 1, zero_lt_one, rfl⟩) ha
    filter_upwards [hp, hu.eventually (gt_mem_nhds ht)] with n hn h
    exact (chord V hn h.le).trans_lt e

/-- One block has attenuation q. Each block uses the same number of sites. -/
structure Block where
  q : ℝ
  pos : 0 < q
  lt : q < 1

namespace Block
variable (B : Block)

def step (n : ℕ) := -Real.log B.q / n
def ratio (n : ℕ) := B.step n * width V

lemma step_pos {n : ℕ} (hn : 0 < n) : 0 < B.step n :=
  div_pos (neg_pos.mpr (Real.log_neg B.pos B.lt)) (by positivity)

lemma plus : Tendsto (fun n => (1 + B.step n) ^ n) atTop (𝓝 B.q⁻¹) := by
  simpa only [step, Real.exp_neg, Real.exp_log B.pos] using
    Real.tendsto_one_add_div_pow_exp (-Real.log B.q)

lemma minus : Tendsto (fun n => (1 - B.step n) ^ n) atTop (𝓝 B.q) := by
  simpa only [step, neg_div, sub_neg_eq_add, Real.exp_log B.pos] using
    Real.tendsto_one_add_div_pow_exp (Real.log B.q)

lemma cost : Tendsto (fun n => (S V (B.ratio V n) 1) ^ n) atTop (𝓝 B.q⁻¹) := by
  have h₁ : Tendsto (B.ratio V) atTop (𝓝 0) := by
    unfold ratio step
    simpa using
      (tendsto_const_div_atTop_nhds_zero_nat (-Real.log B.q)).mul_const (width V)
  have h₂ : ∀ᶠ n in atTop, 0 < B.ratio V n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_pos (B.step_pos hn) (width_pos V)
  have h : Tendsto (fun n : ℕ => n * (S V (B.ratio V n) 1 - 1)) atTop (𝓝 (-Real.log B.q)) := by
    have t := (secant V h₁ h₂).mul_const (-Real.log B.q * width V)
    have inv : slope V * width V = 1 := mul_inv_cancel₀ (slope_pos V).ne'
    rw [mul_left_comm, inv, mul_one] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0, h₂] with n hn e
    have hh : -Real.log B.q * width V = n * B.ratio V n := by
      unfold ratio step
      have h : (n : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hh, mul_left_comm, div_mul_cancel₀ _ e.ne']
  simpa only [add_sub_cancel, Real.exp_neg, Real.exp_log B.pos] using
    Real.tendsto_one_add_pow_exp_of_tendsto h

end Block
end Shannon.Parity

/-!
## Passing finite comparisons to a limit

Subadditivity bounds any change in a valuation by the sum of the
changes of weights. A single continuity statement handles all
ordered, ternary and signed comparisons.
-/

namespace Shannon
open Tensor Target Filter
open scoped Topology

namespace Tensor.Model

variable {ι : Type} [Fintype ι] [Nonempty ι] (M : Model ι)
  {T : Graph} (V : Global T)

lemma perturbation {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    M.price V y ≤ M.price V x + ∑ i, |y i - x i| := by
  have hd (i : ι) : 0 ≤ |y i - x i| := abs_nonneg _
  apply le_trans _ (add_le_add le_rfl (M.upper V hd))
  exact M.combine V hx hd fun i => by linarith [le_abs_self (y i - x i)]

lemma tendsto_price {x : ℕ → ι → ℝ} {y : ι → ℝ}
    (hx : ∀ᶠ n in atTop, ∀ i, 0 ≤ x n i)
    (h : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (y i))) :
    Tendsto (fun n => M.price V (x n)) atTop (𝓝 (M.price V y)) := by
  have hy : ∀ i, 0 ≤ y i :=
    fun i => ge_of_tendsto (h i) (hx.mono fun _ hn => hn i)
  have d : Tendsto (fun n => ∑ i, |x n i - y i|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      ((h i).sub_const (y i)).abs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := M.price V y)).sub d)
    (by simpa using (tendsto_const_nhds (x := M.price V y)).add d)
  · filter_upwards [hx] with n hn
    rw [sub_le_iff_le_add]
    simpa only [abs_sub_comm] using M.perturbation V (y := y) hn
  · exact Eventually.of_forall fun _ => M.perturbation V hy

end Tensor.Model

namespace Parity

variable {T : Graph} {V : Global T} {D : Board} {J : Mask}
  {k : Digit} {a b : ℝ}

lemma down (h : Price V D J k a) (hb : 0 < b) (e : b ≤ a) : Price V D J k b := by
  obtain ⟨_, X, hX, f⟩ := h
  exact ⟨hb, X, e.trans hX, f⟩

/-- Padded boards use positions from w onwards for the ordered blocks. -/
def pad (w : ℕ) (D : Board) (v : ℝ) : Board := fun i =>
  if i < w then D i else ⟨false, if 0 < v then v else 1, by split <;> positivity⟩

def span (w : ℕ) (J : Mask) (m : ℕ) := J ∪ Finset.Ico w (w + m)

lemma span_zero (w : ℕ) (J : Mask) : span w J 0 = J := by simp [span]

lemma span_succ (w : ℕ) (J : Mask) (m : ℕ) :
    span w J (m + 1) = insert (w + m) (span w J m) := by
  ext i
  simp only [span, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert]
  by_cases h : i ∈ J <;> simp [h]
  omega

lemma span_fresh {w} (h : ∀ i ∈ J, i < w) (m : ℕ) : w + m ∉ span w J m := by
  simp [span]
  intro e
  have := h _ e
  omega

lemma old_price {w} (hw : ∀ i ∈ J, i < w) (u : ℝ) :
    Price V (pad w D u) J k a ↔ Price V D J k a := by
  have agree (i) (hi : i ∈ J) : pad w D u i = D i := ite_eq_left (hw i hi)
  have change (B C : Board) (he : ∀ i ∈ J, B i = C i) (h : Price V B J k a) :
      Price V C J k a := by
    apply h.embed id
    · intro x e
      refine ⟨fun i hi => ?_, e.2⟩
      have g := e.1 i hi
      rw [← he i g.1]
      exact g
    · intro x y z e f g r i
      by_cases hi : i ∈ J
      · rw [he i hi]
        exact r i
      have z₂ : ∀ x, part B J k x → x i = 2 := fun x hx => by
        by_contra hn
        exact hi (hx.1 i hn).1
      rw [z₂ y f, z₂ z g, ← z₂ x e]
      exact refl B J _ _
    · exact fun x _ => Finset.prod_congr rfl fun i hi => by rw [he i hi]; rfl
  exact ⟨change _ _ agree, change _ _ fun i hi => (agree i hi).symm⟩

lemma pad_bill {w} (V : Global T) (D : Board) (h : ∀ i ∈ J, i < w) {u : ℝ} (hu : 0 < u)
    (m : ℕ) : bill V (pad w D u) (span w J m) = bill V D J * S V u 1 ^ m := by
  induction m with
  | zero =>
    rw [span_zero, pow_zero, mul_one]
    exact Finset.prod_congr rfl fun i hi => by simp [pad, h i hi]
  | succ m ih =>
    rw [span_succ, bill, Finset.prod_insert (span_fresh h m)]
    change _ * bill V _ _ = _
    rw [ih, pow_succ]
    have e : (pad w D u (w + m)).fee V = S V u 1 := by simp [pad, hu, Site.fee]
    rw [e]
    ring

end Parity
end Shannon

/-!
## Iterating one ordered position

Writing h for the doubled weight divided by the reciprocal slope,
one step has linear part with diagonal 1 and off-diagonal h. Its
eigenvalues are 1+h and 1-h. Only the odd price receives a copy
of the new present letter.
-/

namespace Shannon.Parity
open Tensor Target Region

variable {T : Graph} (V : Global T)

def flowX (t u x y : ℝ) := (t + u) / 2 * x + (t - u) / 2 * (y + width V)
def flowY (t u x y : ℝ) := (t - u) / 2 * x + (t + u) / 2 * y + ((t + u) / 2 - 1) * width V

lemma stepX (t u x y h : ℝ) :
    flowX V ((1 + h) * t) ((1 - h) * u) x y =
    flowX V t u x y + h * width V + h * flowY V t u x y := by
  unfold flowX flowY
  ring

lemma stepY (t u x y h : ℝ) :
    flowY V ((1 + h) * t) ((1 - h) * u) x y = flowY V t u x y + h * flowX V t u x y := by
  unfold flowX flowY
  ring

variable {V} {D : Board} {J : Mask} {w k : ℕ} {x y h : ℝ}

theorem iterate (hw : ∀ i ∈ J, i < w) (hh : 0 < h)
    (X : Price V (pad w D (h * width V)) (span w J k) 1 x)
    (Y : Price V (pad w D (h * width V)) (span w J k) 2 y) (n : ℕ) :
    Price V (pad w D (h * width V)) (span w J (k + n)) 1
      (flowX V ((1 + h) ^ n) ((1 - h) ^ n) x y) ∧
    Price V (pad w D (h * width V)) (span w J (k + n)) 2
      (flowY V ((1 + h) ^ n) ((1 - h) ^ n) x y) := by
  have hu := width_pos V
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, show flowX V 1 1 x y = x by unfold flowX; ring,
      show flowY V 1 1 x y = y by unfold flowY; ring]
    exact ⟨X, Y⟩
  | succ n ih =>
    let a := flowX V ((1 + h) ^ n) ((1 - h) ^ n) x y
    let b := flowY V ((1 + h) ^ n) ((1 - h) ^ n) x y
    have ha : 0 < a := ih.1.pos
    have hb : 0 < b := ih.2.pos
    have j := span_fresh hw (k + n)
    have hX := odd_step j ih.1 ih.2
    have hY := even_step j ih.1 ih.2
    have e : (pad w D (h * width V) (w + (k + n))).total = h * width V := by
      simp [pad, Site.total, mul_pos hh hu]
    rw [e] at hX hY
    rw [Nat.add_succ, span_succ, pow_succ', pow_succ', stepX, stepY]
    have cancel (z : ℝ) : h * width V * z / width V = h * z := by field_simp
    constructor
    · apply down hX (show 0 < a + h * width V + h * b by positivity)
      have t := slope_lower V (show 0 ≤ h * width V * b by positivity)
        (show 0 ≤ a + h * width V by positivity)
      rwa [cancel] at t
    · apply down hY (show 0 < b + h * a by positivity)
      have t := slope_lower V (show 0 ≤ h * width V * a by positivity) hb.le
      rwa [cancel] at t

end Shannon.Parity
