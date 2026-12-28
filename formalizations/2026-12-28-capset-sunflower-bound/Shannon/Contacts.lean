module

public import Shannon.Target
public import Shannon.ContactLaws

@[expose] public section

/-!
# Normalized supporting points of the ordered valuation

Write `x = v/F(v)` and `y = 1/F(v)` for the minimizing ratio at
frequency `p`. The supporting line is valid also at inputs coming
from other comparisons. This lets every product use the same profile.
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
  py : 1-p ≤ y
  x_le : x ≤ 1
  y_le : y ≤ 1
  cost : S V (x/y) 1 = 1/y
  line : ∀ {a b : ℝ}, 0 ≤ a → 0 < b → p / x * a + (1-p) / y * b ≤ S V a b

namespace Contact
variable {V : Global T} (t : Contact V)

def v := t.x / t.y
lemma other : 0 < 1-t.p := sub_pos.mpr t.p_lt
lemma xp : 0 < t.x := t.p_pos.trans_le t.px
lemma yp : 0 < t.y := t.other.trans_le t.py
lemma vp : 0 < t.v := div_pos t.xp t.yp
lemma value : S V t.v 1 = 1/t.y := t.cost
lemma bill : Binary.s V t.v = 1/t.y := by rw [← section_one]; exact t.cost
lemma unit : S V t.x t.y = 1 := by
  rw [S_scale V _ _ t.xp.le t.yp,t.cost,mul_one_div,div_self t.yp.ne']

lemma normalized {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    t.p * a + (1-t.p) * b ≤ t.y * S V (t.v*a) b := by
  have hx := t.xp
  have hy := t.yp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (t.line (mul_nonneg t.vp.le ha) hb) hy.le)
  unfold v
  field_simp

theorem exists_at (V : Global T) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ t : Contact V, t.p = p := by
  have ho := sub_pos.mpr hp'
  obtain ⟨w,h⟩ := (ordered.contactLaws V).exists_contact (p := ![p,1-p])
    (by intro i; fin_cases i <;> simp [hp.le,ho.le]) (by simp [Fin.sum_univ_two])
  have hw : S V (w 0) (w 1) = 1 := by
    rw [S,show ![w 0,w 1] = w by ext i; fin_cases i <;> rfl,h.unit]
  have hy : 0 < w 1 := ho.trans_le (h.le 1)
  refine ⟨⟨p,w 0,w 1,hp,hp',h.le 0,h.le 1,
    (ordered.lower V w 0).trans_eq h.unit,(ordered.lower V w 1).trans_eq h.unit,?_,?_⟩,rfl⟩
  · rw [S_scale V _ _ (hp.trans_le (h.le 0)).le hy] at hw
    exact (eq_div_iff hy.ne').mpr ((mul_comm _ _).trans hw)
  · intro a b ha hb
    have e := h.support ![a,b] (by intro i; fin_cases i <;> simp [ha,hb.le])
    simpa [Fin.sum_univ_two,S,div_mul_eq_mul_div] using e

end Contact

variable {V : Global T}

lemma second_le (V : Global T) (a b : ℝ) : b ≤ S V a b := ordered.lower V ![_,_] 1
lemma sp {a b : ℝ} (V : Global T) (hb : 0 < b) : 0 < S V a b :=
  hb.trans_le (second_le V a b)

/-- One signed position at arbitrary positive arm weights. -/
theorem signed_step (V : Global T) {a b c v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hv : 0 < v) :
    A V a (S V (v*c) (v*a+b)) (S V (v*b) c) ≤ S V v 1 * A V a b c := by
  have e := add_pos (mul_pos hv ha) hb
  have h := V.signed_step v.toNNReal a.toNNReal b.toNNReal c.toNNReal
    (Real.toNNReal_pos.mpr hv) (Real.toNNReal_pos.mpr ha)
    (Real.toNNReal_pos.mpr hb) (Real.toNNReal_pos.mpr hc)
  have left := Binary.value V (a := v*c) (b := v*a+b) e
    (g := Signed.sun (v.toNNReal*c.toNNReal) (v.toNNReal*a.toNNReal+b.toNNReal)
      (mul_pos (Real.toNNReal_pos.mpr hv) (Real.toNNReal_pos.mpr hc)))
    (by rw [Real.toNNReal_add (mul_pos hv ha).le hb.le,Real.toNNReal_mul hv.le,
      Real.toNNReal_mul hv.le]; rfl)
  have right := Binary.value V (a := v*b) (b := c) hc
    (g := Signed.sun (v.toNNReal*b.toNNReal) c.toNNReal
      (mul_pos (Real.toNNReal_pos.mpr hv) (Real.toNNReal_pos.mpr hb)))
    (by rw [Real.toNNReal_mul hv.le]; rfl)
  have charge := Binary.value V (a := v) (b := 1) zero_lt_one
    (g := Signed.sun v.toNNReal 1 (Real.toNNReal_pos.mpr hv)) (by simp [Signed.sun])
  rw [A_eq V ha,A_eq V ha,ordered_value V _ _ e,ordered_value V _ _ hc,
    ordered_value V _ _ zero_lt_one,← left,← right,← charge]
  exact h

end Shannon.Axial
