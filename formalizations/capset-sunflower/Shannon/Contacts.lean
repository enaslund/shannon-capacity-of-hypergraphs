module

public import Shannon.Target
public import Shannon.ContactLaws

@[expose] public section

/-!
# Supporting lines for the three alphabets

Fix 0 < p < 1. Maximize x^p y^(1−p) subject to S(x,y) ≤ 1.
At the maximizer, S(x,y) = 1 and the line pa/x + (1−p)b/y
bounds S(a,b) from below. We use the same line at many inputs.
Normalizing the second weight to 1 gives S(x/y,1) = 1/y.
-/

noncomputable section
namespace Shannon.Axial
open Tensor Target

variable {T : Graph}

structure Contact (V : Global T) where
  p : ℝ
  x : ℝ
  y : ℝ
  p_pos : 0 < p
  p_lt : p < 1
  px : p ≤ x
  py : 1 - p ≤ y
  x_le : x ≤ 1
  y_le : y ≤ 1
  unit : S V x y = 1
  line : ∀ {a b : ℝ}, 0 ≤ a → 0 < b → p / x * a + (1 - p) / y * b ≤ S V a b

namespace Contact
variable {V : Global T} (t : Contact V)

def v := t.x / t.y
lemma other : 0 < 1 - t.p := sub_pos.mpr t.p_lt
lemma xp : 0 < t.x := t.p_pos.trans_le t.px
lemma yp : 0 < t.y := t.other.trans_le t.py
lemma vp : 0 < t.v := div_pos t.xp t.yp
lemma value : S V t.v 1 = 1 / t.y := by
  have h := t.unit
  rw [S_scale V _ _ t.xp.le t.yp] at h
  exact (eq_div_iff t.yp.ne').mpr ((mul_comm _ _).trans h)

lemma bill : Binary.s V t.v = 1 / t.y := by rw [← section_one]; exact t.value

lemma normalized {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    t.p * a + (1 - t.p) * b ≤ t.y * S V (t.v * a) b := by
  have hx := t.xp
  have hy := t.yp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (t.line (mul_nonneg t.vp.le ha) hb) hy.le)
  unfold v
  field_simp

theorem exists_at (V : Global T) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ t : Contact V, t.p = p := by
  have ho := sub_pos.mpr hp'
  obtain ⟨w, h⟩ := (ordered.contactLaws V).exists_contact (p := ![p, 1 - p])
    (by intro i; fin_cases i <;> simp [hp.le, ho.le]) (by simp [Fin.sum_univ_two])
  have hw : S V (w 0) (w 1) = 1 := by
    rw [S, show ![w 0, w 1] = w by ext i; fin_cases i <;> rfl, h.unit]
  refine ⟨⟨p, w 0, w 1, hp, hp', h.le 0, h.le 1,
    (ordered.lower V w 0).trans_eq h.unit, (ordered.lower V w 1).trans_eq h.unit, hw, ?_⟩, rfl⟩
  intro a b ha hb
  have e := h.support ![a, b] (by intro i; fin_cases i <;> simp [ha, hb.le])
  simpa [Fin.sum_univ_two, S, div_mul_eq_mul_div] using e

end Contact

variable {V : Global T}

lemma second_le (V : Global T) (a b : ℝ) : b ≤ S V a b := ordered.lower V ![_, _] 1
lemma sp {a b : ℝ} (V : Global T) (hb : 0 < b) : 0 < S V a b :=
  hb.trans_le (second_le V a b)

/-- One signed position at arbitrary positive arm weights. -/
theorem signed_step (V : Global T) {a b c v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hv : 0 < v) :
    A V a (S V (v * c) (v * a + b)) (S V (v * b) c) ≤ S V v 1 * A V a b c := by
  have e := add_pos (mul_pos hv ha) hb
  have h := V.signed_step v.toNNReal a.toNNReal b.toNNReal c.toNNReal
    (Real.toNNReal_pos.mpr hv) (Real.toNNReal_pos.mpr ha)
    (Real.toNNReal_pos.mpr hb) (Real.toNNReal_pos.mpr hc)
  have left := Binary.value V (a := v * c) (b := v * a + b) e
    (g := Signed.sun (v.toNNReal * c.toNNReal) (v.toNNReal * a.toNNReal + b.toNNReal)
      (mul_pos (Real.toNNReal_pos.mpr hv) (Real.toNNReal_pos.mpr hc)))
    (by rw [Real.toNNReal_add (mul_pos hv ha).le hb.le, Real.toNNReal_mul hv.le,
      Real.toNNReal_mul hv.le]; rfl)
  have right := Binary.value V (a := v * b) (b := c) hc
    (g := Signed.sun (v.toNNReal * b.toNNReal) c.toNNReal
      (mul_pos (Real.toNNReal_pos.mpr hv) (Real.toNNReal_pos.mpr hb)))
    (by rw [Real.toNNReal_mul hv.le]; rfl)
  have charge := Binary.value V (a := v) (b := 1) zero_lt_one
    (g := Signed.sun v.toNNReal 1 (Real.toNNReal_pos.mpr hv)) (by simp [Signed.sun])
  rw [A_eq V ha, A_eq V ha, ordered_value V _ _ e, ordered_value V _ _ hc,
    ordered_value V _ _ zero_lt_one, ← left, ← right, ← charge]
  exact h

end Shannon.Axial

/-!
## Supporting lines for the signed valuation

Keep both arm coefficients when adjoining a position. Interchanging the
arms lets us put the larger coefficient on the branch containing the new
copy of the center. All finite sequences give lower bounds on one common
coefficient for the center at equal arms.
-/

namespace Shannon.Axial
open Tensor Target

variable {V : Global cap}

/-- The difference between the two arm coefficients is `t`. -/
def Line (V : Global cap) (d t : ℝ) : Prop :=
  t ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 < c →
    d * a + (1 + t) / 2 * b + (1 - t) / 2 * c ≤ A V a b c

lemma Line.start (V : Global cap) : Line V 0 1 := by
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  intro a b c _ _ _
  have h : b ≤ A V a b c := signed.lower V ![_, _, _] 1
  linarith

theorem Line.step {d t : ℝ} (h : Line V d t) (u : Contact V) :
    Line V (u.y * d + (1 - u.p) * u.v * ((1 + t) / 2)) (|1 - 2 * u.p| * t) := by
  have ht := h.1.1
  have ht' := h.1.2
  have hp := u.p_pos
  have hp' := u.p_lt
  have hv := u.vp
  have hy := u.yp
  have ht₁ : |1 - 2 * u.p| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  refine ⟨⟨by positivity, (mul_le_mul_of_nonneg_right ht₁ ht).trans (by linarith)⟩, ?_⟩
  intro a b c ha hb hc
  have step (b c : ℝ) (h₁ : 0 < b) (h₂ : 0 < c) :
      (u.y * d + (1 - u.p) * u.v * ((1 + t) / 2)) * a + (1 + (1 - 2 * u.p) * t) / 2 * b +
      (1 - (1 - 2 * u.p) * t) / 2 * c ≤ A V a b c := by
    have e := add_pos (mul_pos hv ha) h₁
    have h₃ := h.2 ha (sp (a := u.v * c) V e) (sp (a := u.v * b) V h₂)
    have w := mul_le_mul_of_nonneg_left (h₃.trans (signed_step V ha h₁ h₂ hv)) hy.le
    rw [u.value, ← mul_assoc, mul_one_div, div_self hy.ne', one_mul] at w
    have p := mul_le_mul_of_nonneg_left (u.normalized h₂.le e)
      (show 0 ≤ (1 + t) / 2 by linarith)
    have q := mul_le_mul_of_nonneg_left (u.normalized h₁.le h₂)
      (show 0 ≤ (1 - t) / 2 by linarith)
    linarith only [p, q, w]
  rcases le_total 0 (1 - 2 * u.p) with hs|hs
  · rw [abs_of_nonneg hs]
    exact step b c hb hc
  · rw [abs_of_nonpos hs, A_swap V a b c]
    linarith only [step c b hc hb]

def rates (V : Global cap) : Set ℝ := {d | ∃ t, Line V d t}

def rate (V : Global cap) := sSup (rates V)

theorem rate_le (V : Global cap) : rate V ≤ 1 := by
  apply csSup_le (show (rates V).Nonempty from ⟨0, 1, Line.start V⟩)
  rintro d ⟨t, h⟩
  linarith only [h.2 zero_lt_one zero_lt_one zero_lt_one, A_total V]

theorem Line.le_rate {d t : ℝ} (h : Line V d t) : d ≤ rate V := by
  refine le_csSup ?_ (show d ∈ rates V from ⟨_, h⟩)
  refine ⟨1, ?_⟩
  rintro r ⟨s, g⟩
  linarith only [g.2 zero_lt_one zero_lt_one zero_lt_one, A_total V]

theorem rate_lower (V : Global cap) : 1 / 4 ≤ rate V := by
  obtain ⟨u, hu⟩ := Contact.exists_at V (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hv : 1 / 2 ≤ u.v := (le_div_iff₀ u.yp).mpr (by linarith [u.y_le, u.px])
  have h := ((Line.start V).step u).le_rate
  rw [hu] at h
  linarith

theorem rate_line (V : Global cap) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rate V * a + b ≤ A V a b b := by
  rw [← le_sub_iff_add_le, ← le_div_iff₀ ha]
  apply csSup_le (show (rates V).Nonempty from ⟨0, 1, Line.start V⟩)
  rintro d ⟨t, h⟩
  rw [le_div_iff₀ ha]
  linarith only [h.2 ha hb hb]

end Shannon.Axial

/-!
## Contacts on a ternary line with one exceptional weight

We use the total mass of the equal pair as the first coordinate. In these
coordinates the upper and lower bounds needed for the contact theorem
follow from the two independent letters and the singleton.
-/

namespace Shannon.Axial
open Tensor Target

variable {T : Graph}

structure TritContact (V : Global T) where
  p : ℝ
  a : ℝ
  b : ℝ
  p_pos : 0 < p
  p_lt : p < 1
  pa : 1 - p ≤ 2 * a
  pb : p ≤ b
  a_le : 2 * a ≤ 1
  b_le : b ≤ 1
  unit : K V a a b = 1
  line : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → (1 - p) / a * x + p / b * y ≤ K V x x y

namespace TritContact
variable {V : Global T} (t : TritContact V)

lemma ap : 0 < t.a := by linarith [t.p_lt, t.pa]
lemma bp : 0 < t.b := t.p_pos.trans_le t.pb

/-- The exceptional letter has unit weight in a mask product. -/
def ordinary := t.a / t.b

lemma ordinary_pos : 0 < t.ordinary := div_pos t.ap t.bp

lemma bill : K V t.ordinary t.ordinary 1 = 1 / t.b := by
  have h := ternary.scale V ![t.a, t.a, t.b] (inv_nonneg.mpr t.bp.le)
  rw [show ternary.price V ![t.a, t.a, t.b] = 1 from t.unit, mul_one] at h
  rw [K, one_div, ← h]
  congr 1
  funext i
  fin_cases i <;> simp [ordinary, div_eq_mul_inv, mul_comm, t.bp.ne']

private def paired (V : Global T) (x : Fin 2 → ℝ) :=
  K V (x 0 / 2) (x 0 / 2) (x 1)

private theorem laws (V : Global T) : ContactLaws (paired V) where
  lower x hx i := by
    fin_cases i
    · exact ternary.lower V ![x 0 / 2, x 0 / 2, x 1] 0
    · exact (half_le_self (hx 1)).trans (ternary.lower V ![x 0 / 2, x 0 / 2, x 1] 2)
  upper x hx := by
    rw [Fin.sum_univ_two]
    have e := div_nonneg (hx 0) (by norm_num : (0 : ℝ) ≤ 2)
    exact (K_upper V _ _ _ e e (hx 1)).trans_eq (by ring)
  mix w u v α β hu hv hα hβ h := by
    apply ternary.mix V _ _ hα hβ
    · intro i
      fin_cases i <;> simp <;> linarith [h 0, h 1]
    · intro i
      fin_cases i <;> simp [hu, div_nonneg]
    · intro i
      fin_cases i <;> simp [hv, div_nonneg]

theorem exists_at (V : Global T) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ t : TritContact V, t.p = p := by
  have hq := sub_pos.mpr hp'
  obtain ⟨w, h⟩ := (laws V).exists_contact (p := ![1 - p, p])
    (by intro i; fin_cases i <;> simp [hp.le, hq.le]) (by simp [Fin.sum_univ_two])
  have hw : K V (w 0 / 2) (w 0 / 2) (w 1) = 1 := h.unit
  have h0 : 0 < w 0 := hq.trans_le (h.le 0)
  have h1 : 0 < w 1 := hp.trans_le (h.le 1)
  have e0 : 1 - p ≤ 2 * (w 0 / 2) := (h.le 0).trans_eq (by ring)
  refine ⟨⟨p, w 0 / 2, w 1, hp, hp', e0, h.le 1, (K_lower V _ _ (by positivity)).trans_eq hw,
    (ternary.lower V ![w 0 / 2, w 0 / 2, w 1] 2).trans_eq hw, hw, ?_⟩, rfl⟩
  intro x y hx hy
  have e := h.support ![2 * x, y] (by intro i; fin_cases i <;> simp [hx, hy])
  simp [Fin.sum_univ_two, paired] at e
  refine le_trans (le_of_eq ?_) e
  field_simp

end TritContact
end Shannon.Axial
