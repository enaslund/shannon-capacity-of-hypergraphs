module

public import CompleteGraph.Growth
public import CompleteGraph.Gap

@[expose] public section

/-!
# From binary growth to a rate for every alphabet

We only transform the logarithmic deficit when it is positive. In
particular the proof never assumes that √10 bounds the capacities above.
-/

noncomputable section
namespace Shannon.Complete.Growth
open Real

def deficit (n : ℕ) := log 10 / 2 - log (k n)

theorem deficit_anti {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) :
    deficit n ≤ deficit m := by
  have : NeZero m := ⟨hm.ne'⟩
  exact sub_le_sub_left (log_le_log (k_pos _) (k_mono hm hn)) _

theorem decrease (n : ℕ) [NeZero n] :
    gain (deficit n) ≤ deficit n - deficit (n+1) := by
  unfold deficit
  rw [gain_log (k_pos _)]
  linarith only [log_le_log (one_pos.trans_le (one_le_F _)) (F_step n)]

theorem lower_iff {n : ℕ} [NeZero n] {d : ℝ} :
    √10 * exp (-d) < k n ↔ deficit n < d := by
  rw [← log_lt_log_iff (by positivity) (k_pos n),log_mul (by positivity) (by positivity),
    log_sqrt (by norm_num),log_exp,deficit]
  constructor <;> intro <;> linarith

/-- A tangent estimate for the inverse power at a single step. -/
theorem increment {r x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : r*x^β ≤ x-y) :
    x^(-δ) + r*δ ≤ y^(-δ) := by
  have hd := δ_pos
  have v : r*x^δ ≤ 1-y/x := by
    rw [β,rpow_add hx,rpow_one] at h
    rw [← div_self hx.ne',← sub_div,le_div_iff₀ hx]
    linarith only [h]
  have w : log (y/x) ≤ -(r*x^δ) := by
    linarith only [v,log_le_sub_one_of_pos (div_pos hy hx)]
  have e : 1 + r*δ*x^δ ≤ (y/x)^(-δ) := by
    rw [rpow_def_of_pos (div_pos hy hx)]
    refine le_trans ?_ (add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_right w hd.le]
  rw [div_rpow hy.le hx.le,le_div_iff₀ (rpow_pos_of_pos hx _)] at e
  have c : x^δ*x^(-δ) = 1 := by rw [← rpow_add hx,add_neg_cancel,rpow_zero]
  calc
    _ = (1 + r*δ*x^δ)*x^(-δ) := by rw [add_mul,mul_assoc (r*δ),c]; ring
    _ ≤ y^(-δ) := e

def Envelope (r a : ℝ) := ∀ ⦃x : ℝ⦄, 0 < x → x ≤ a → r * x^β ≤ gain x

/-- The accumulated change of variable, stated for any starting bound. -/
theorem Envelope.accumulate_for {r a : ℝ} (law : Envelope r a)
    (u : ℕ → ℝ) (anti : ∀ {m n : ℕ}, 0 < m → m ≤ n → u n ≤ u m)
    (drop : ∀ n : ℕ, [NeZero n] → gain (u n) ≤ u n - u (n+1))
    {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) {d : ℝ}
    (seed : u m < d) (cut : d ≤ a) (pos : 0 < u n) :
    d^(-δ) + r*δ*((n:ℝ)-m) < (u n)^(-δ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [sub_self,mul_zero,add_zero]
    exact rpow_lt_rpow_of_neg pos seed (neg_neg_of_pos δ_pos)
  | succ n hn ih =>
    have : NeZero n := ⟨(hm.trans_le hn).ne'⟩
    have prev := pos.trans_le (anti (hm.trans_le hn) (Nat.le_succ n))
    have grow := law prev ((anti hm hn).trans (seed.le.trans cut))
    have step := increment prev pos (grow.trans (drop n))
    push_cast
    linarith only [ih prev,step]

theorem Envelope.accumulate {r a : ℝ} (law : Envelope r a)
    {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) {d : ℝ}
    (seed : deficit m < d) (cut : d ≤ a) (pos : 0 < deficit n) :
    d^(-δ) + r*δ*((n:ℝ)-m) < (deficit n)^(-δ) :=
  law.accumulate_for deficit deficit_anti decrease hm hn seed cut pos

theorem exponent : (-δ)⁻¹ = -(log 3 / log 2) := by rw [δ,inv_neg,inv_div]

theorem deficit_of_inverse {x y : ℝ} (hy : 0 < y) (h : 0 < x → y < x^(-δ)) :
    x < y^(-(log 3/log 2)) := by
  rw [← exponent]
  rcases lt_or_ge 0 x with pos|neg
  · have hd := neg_neg_of_pos δ_pos
    have k := rpow_lt_rpow_of_neg hy (h pos) (inv_neg''.mpr hd)
    rwa [rpow_rpow_inv pos.le hd.ne] at k
  · exact neg.trans_lt (rpow_pos_of_pos hy _)

/-- Continue from a strict seed at any alphabet size. -/
theorem Envelope.continue_from {r a : ℝ} (law : Envelope r a) (hr : 0 ≤ r)
    {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) {d : ℝ} (hd : 0 < d)
    (seed : deficit m < d) (cut : d ≤ a) :
    √10 * exp (-((d^(-δ) + r*δ*((n:ℝ)-m))^(-(log 3/log 2)))) < k n := by
  have : NeZero n := ⟨(hm.trans_le hn).ne'⟩
  have dpos := δ_pos
  have hmn : 0 ≤ (n:ℝ) - m := sub_nonneg.mpr (by exact_mod_cast hn)
  exact lower_iff.mpr (deficit_of_inverse (by positivity) (law.accumulate hm hn seed cut))

end Shannon.Complete.Growth
