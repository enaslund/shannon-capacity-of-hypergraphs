module

public import CompleteGraph.Progress.Scale

@[expose] public section

/-!
# A logarithmic correction to the lower bound

One full step of the deficit recursion increases the time f by at
least 1 + 9/(8 f). Subtracting (9/8) log (f + 9/8) from the time
leaves a quantity that increases by at least one on each step.
-/

noncomputable section
namespace Shannon.Complete.Growth
open Real

theorem Piece.increment {a b u v x y : ℝ} {f : ℝ → ℝ}
    (h : Piece a b u v f) (hx : 0 < x) (ay : a ≤ y) (yx : y ≤ x) (xb : x ≤ b)
    (drop : gain x ≤ x-y) : 1 + 1.125 / f x ≤ f y - f x := by
  have hf := h.pos x (ay.trans yx) xb
  have he := h.speed (ay.trans yx) xb
  have hg : 0 < gain x := pos_of_mul_pos_right
    ((show 0 < 3*x by positivity).trans_le he) (by positivity)
  have hj := h.jump ay yx xb le_rfl hx
  have hz : 4*x*gain x + 3*gain x*gain x ≤ 4*x*gain x*(f y - f x) := by
    have z := mul_le_mul drop (show 4*x+3*gain x ≤ 4*x+3*(2*x-y-x) by linarith)
      (by positivity) ((gain_nn _).trans drop)
    linarith only [hj,z]
  apply le_of_mul_le_mul_left _ (show 0 < 4*x*gain x by positivity)
  have hk : 4*x*(1.125 / f x) ≤ 3*gain x := by
    rw [← mul_div_assoc,div_le_iff₀ hf]
    linarith only [he]
  linarith only [hz,mul_le_mul_of_nonneg_right hk hg.le]

namespace Curve

private lemma log_step {t w : ℝ} (ht : 0 < t) (hw : 0 < w) {c : ℝ}
    (he : c*(t + 1.125) ≤ t*(w-t)) :
    c + 1.125 * (log (w+1.125)-log (t+1.125)) ≤ w-t := by
  have l := log_le_sub_one_of_pos
    (by positivity : 0 < (w+1.125)/(t+1.125))
  rw [log_div (by positivity) (by positivity),le_sub_iff_add_le,
    le_div_iff₀ (by positivity)] at l
  apply le_of_mul_le_mul_right _ (show 0 < t + 1.125 by positivity)
  linarith only [he,l]

private lemma log_nn {m n : ℕ} {s : ℝ} (hmn : m ≤ n) (hs : 0 ≤ s) :
    0 ≤ log (((n:ℝ)+s+1.125)/((m:ℝ)+s+1.125)) :=
  log_nonneg ((one_le_div (by positivity)).mpr
    (add_le_add_left (add_le_add_left (by exact_mod_cast hmn) _) _))

variable {b v : ℝ}

theorem rate_log (hb : 0 < b) (h : Curve (b/3) b (2*v) v)
    (D : ℕ → ℝ) (anti : ∀ {m n : ℕ}, 0 < m → m ≤ n → D n ≤ D m)
    (drop : ∀ n : ℕ, [NeZero n] → gain (D n) ≤ D n - D (n+1))
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (init : D m ≤ b)
    {s : ℝ} (hs : 0 ≤ s) (start : (m:ℝ)+s ≤ v) :
    D n < 9.36 * ((n:ℝ)+s+1.125*log (((n:ℝ)+s+1.125)/((m:ℝ)+s+1.125)))^(-p) := by
  have hm' : 0 < (m:ℝ)+s := by positivity
  have hn : 0 < (n:ℝ)+s := add_pos_of_pos_of_nonneg (by exact_mod_cast hm.trans_le hmn) hs
  have hs' := add_pos_of_pos_of_nonneg hn
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.125) (log_nn hmn hs))
  by_cases d : 0 < D n
  swap
  · exact (le_of_not_gt d).trans_lt (by positivity)
  obtain ⟨a,t,small,f,hf⟩ := small_end hb h d
  have lower {j} (hj : m ≤ j) (jn : j ≤ n) : a < D j :=
    small.trans_le (anti (hm.trans_le hj) jn)
  have upper {j} (hj : m ≤ j) : D j ≤ b := (anti hm hj).trans init
  have main (j) (hj : m ≤ j) (jn : j ≤ n) : (j:ℝ)+s ≤ f (D j) ∧
      (j:ℝ)+s+1.125*(log (f (D j)+1.125) - log ((m:ℝ)+s+1.125)) ≤ f (D j) := by
    induction j, hj using Nat.le_induction with
    | base =>
      have i := start.trans (hf.stop.ge.trans (hf.anti (lower le_rfl jn).le init le_rfl))
      have e := log_step (c := 0) hm' (hm'.trans_le i)
        (by rw [zero_mul]; exact mul_nonneg hm'.le (sub_nonneg.mpr i))
      exact ⟨i,by linarith only [e]⟩
    | succ j hj ih =>
      have : NeZero j := ⟨(hm.trans_le hj).ne'⟩
      have js := Nat.le_succ j
      have l := lower (hj.trans js) jn
      have hp := hf.pos _ (lower hj (js.trans jn)).le (upper hj)
      have hq := hf.pos _ l.le (upper (hj.trans js))
      have inc := hf.increment (d.trans_le (anti (hm.trans_le hj) (js.trans jn)))
        l.le (anti (hm.trans_le hj) js) (upper hj) (drop j)
      have he := log_step (c := 1) hp hq (by
        have w := (div_le_iff₀ hp).mp (le_sub_iff_add_le'.mpr inc)
        linarith only [w])
      obtain ⟨ih₁,ih₂⟩ := ih (js.trans jn)
      push_cast
      constructor
      · linarith only [inc,ih₁,show 0 ≤ 1.125 / f (D j) by positivity]
      · linarith only [ih₂,he]
  obtain ⟨base,integrated⟩ := main n hmn le_rfl
  rw [rpow_neg hs'.le,← div_eq_mul_inv,lt_div_iff₀ (rpow_pos_of_pos hs' _)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hs'.le ?_ p_pos.le) d.le) (hf.price _ small.le (upper hmn))
  rw [log_div (by positivity) (by positivity)]
  have z := log_le_log (by positivity) (add_le_add_left base 1.125)
  linarith only [integrated,z]

theorem rate (hb : 0 < b) (h : Curve (b/3) b (2*v) v)
    (D : ℕ → ℝ) (anti : ∀ {m n : ℕ}, 0 < m → m ≤ n → D n ≤ D m)
    (drop : ∀ n : ℕ, [NeZero n] → gain (D n) ≤ D n - D (n+1))
    {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (init : D m ≤ b)
    {s : ℝ} (hs : 0 ≤ s) (start : (m:ℝ)+s ≤ v) :
    D n < 9.36 * ((n:ℝ)+s)^(-p) := by
  have hn : 0 < (n:ℝ)+s := add_pos_of_pos_of_nonneg (by exact_mod_cast hm.trans_le hmn) hs
  exact (rate_log hb h D anti drop hm hmn init hs start).trans_le
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hn (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (log_nn hmn hs))) (neg_nonpos.mpr p_pos.le)) (by norm_num))

end Curve
end Shannon.Complete.Growth
