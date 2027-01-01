module

public import CompleteGraph.Phase

@[expose] public section

/-!
# A change of variable for the logarithmic deficit

On an interval [a,b] we certify a decreasing function f. Whenever
the deficit drops from x to y by at least gain x, f increases by at
least 1 + 9/(8 f x). The stronger comparison in `jump` allows the
two endpoints to lie on different segments. The identity
2^p = 3 allows the same certificate to be used on [a/3,b/3].
-/

noncomputable section
namespace Shannon.Complete.Growth
open Real

theorem gain_nn (x : ℝ) : 0 ≤ gain x := by
  unfold gain
  apply sub_nonneg.mpr
  exact (log_exp _).ge.trans (log_le_log (exp_pos _) (le_F _))

theorem two_pow_p : (2:ℝ)^p = 3 := by
  rw [p,rpow_def_of_pos (by norm_num),mul_div_cancel₀ _ (log_pos (by norm_num)).ne',
    exp_log (by norm_num)]

structure Piece (a b u v : ℝ) (f : ℝ → ℝ) : Prop where
  start : f a = u
  stop : f b = v
  pos : ∀ x, a ≤ x → x ≤ b → 0 < f x
  price : ∀ x, a ≤ x → x ≤ b → x * (f x)^p < 9.36
  anti : ∀ {x y}, a ≤ y → y ≤ x → x ≤ b → f x ≤ f y
  speed : ∀ {x}, a ≤ x → x ≤ b → 3*x ≤ 2*f x*gain x
  jump : ∀ {x y z}, a ≤ y → y ≤ z → z ≤ b → z ≤ x → 0 < x →
    (z-y)*(4*x+3*(2*x-y-z)) ≤ 4*x*gain x*(f y - f z)

def Curve (a b u v : ℝ) := ∃ f : ℝ → ℝ, Piece a b u v f

namespace Curve
variable {a b c u v w : ℝ}

theorem join (hab : a ≤ b) (hbc : b ≤ c)
    (h : Curve a b u v) (k : Curve b c v w) : Curve a c u w := by
  obtain ⟨f,h⟩ := h
  obtain ⟨g,k⟩ := k
  let F := fun x => if x ≤ b then f x else g x
  have left {x} (hx : x ≤ b) : F x = f x := ite_eq_left hx
  have right {x} (hx : b ≤ x) : F x = g x := by
    rcases hx.eq_or_lt with rfl|lt
    · exact (left le_rfl).trans (h.stop.trans k.start.symm)
    · exact ite_eq_right lt.not_ge
  refine ⟨F, (left hab).trans h.start,(right hbc).trans k.stop,?_,?_,?_,?_,?_⟩
  · intro x ax xc
    rcases le_total x b with xb|bx
    · rw [left xb]; exact h.pos x ax xb
    · rw [right bx]; exact k.pos x bx xc
  · intro x ax xc
    rcases le_total x b with xb|bx
    · rw [left xb]; exact h.price x ax xb
    · rw [right bx]; exact k.price x bx xc
  · intro x y ay yx xc
    rcases le_total x b with xb|bx
    · rw [left xb,left (yx.trans xb)]
      exact h.anti ay yx xb
    rw [right bx]
    rcases le_total b y with by'|yb
    · rw [right by']; exact k.anti by' yx xc
    rw [left yb]
    exact (k.anti le_rfl bx xc).trans
      (k.start.trans h.stop.symm ▸ h.anti ay yb le_rfl : g b ≤ f y)
  · intro x ax xc
    rcases le_total x b with xb|bx
    · rw [left xb]; exact h.speed ax xb
    · rw [right bx]; exact k.speed bx xc
  · intro x y z ay yz zc zx hx
    rcases le_total z b with zb|bz
    · rw [left zb,left (yz.trans zb)]
      exact h.jump ay yz zb zx hx
    rw [right bz]
    rcases le_total b y with by'|yb
    · rw [right by']; exact k.jump by' yz zc zx hx
    rw [left yb]
    have hl := h.jump ay yb le_rfl (bz.trans zx) hx
    have hr := k.jump le_rfl bz zc zx hx
    rw [h.stop] at hl
    rw [k.start] at hr
    linarith only [hl,hr]

theorem scale (h : Curve a b u v) : Curve (a/3) (b/3) (2*u) (2*v) := by
  obtain ⟨f,h⟩ := h
  have left {x} (hx : a/3 ≤ x) : a ≤ 3*x := by linarith
  have right {x} (hx : x ≤ b/3) : 3*x ≤ b := by linarith
  have mid {x y : ℝ} (h : y ≤ x) : 3*y ≤ 3*x := by linarith
  refine ⟨fun x => 2*f (3*x),?_,?_,?_,?_,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0),h.start]
  · rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0),h.stop]
  · intro x ax xb
    exact mul_pos (by norm_num) (h.pos (3*x) (left ax) (right xb))
  · intro x ax xb
    rw [mul_rpow (by norm_num) (h.pos (3*x) (left ax) (right xb)).le,two_pow_p,← mul_assoc,mul_comm x]
    exact h.price _ (left ax) (right xb)
  · intro x y ay yx xb
    exact mul_le_mul_of_nonneg_left (h.anti (left ay) (mid yx) (right xb)) (by norm_num)
  · intro x ax xb
    have ha := left ax
    have hb := right xb
    have g := (h.speed ha hb).trans
      (mul_le_mul_of_nonneg_left (triple x) (by have := h.pos _ ha hb; positivity))
    linarith only [g]
  · intro x y z ay yz zb zx hx
    have a' := left ay
    have m := mid yz
    have b' := right zb
    have g := h.jump a' m b' (mid zx) (by positivity)
    have k := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (triple x) (show 0 ≤ 4*(3*x) by positivity))
      (sub_nonneg.mpr (h.anti a' m b'))
    linarith only [g,k]

theorem repeat_scale (hb : 0 < b) (h : Curve (b/3) b (2*v) v) (j : ℕ) :
    ∃ t, Curve (b/3^(j+1)) b t v := by
  induction j with
  | zero => exact ⟨_,by simpa using h⟩
  | succ j ih =>
    obtain ⟨t,g⟩ := ih
    have le := div_le_self hb.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := j+1))
    exact ⟨2*t,by
      rw [pow_succ,← div_div]
      exact join (div_le_div_of_nonneg_right le (by norm_num)) (by linarith) g.scale h⟩

theorem small_end (hb : 0 < b) (h : Curve (b/3) b (2*v) v) {x : ℝ} (hx : 0 < x) :
    ∃ a t, a < x ∧ Curve a b t v := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (b/x) (by norm_num : (1:ℝ) < 3)
  obtain ⟨t,g⟩ := repeat_scale hb h j
  refine ⟨_,t,?_,g⟩
  have s := (div_lt_iff₀ hx).mp hj
  rw [div_lt_iff₀ (by positivity),pow_succ]
  linarith only [s,hb]

end Curve
end Shannon.Complete.Growth
