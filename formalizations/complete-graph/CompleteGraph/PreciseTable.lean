module

public import CompleteGraph.Intervals

/-!
# Strict lower bounds at fifteen decimal places

Use the profile and depth from each move, starting at the refined
four-letter bound. Carry the logarithm in units of 10⁻¹⁷. No intermediate
step rounds to the displayed precision. Outside the table monotonicity
keeps the final lower bound valid.
-/

@[expose] public section
namespace Shannon.Complete
open Real Arms.Numeric

namespace Ladder

/-- Downward rounding of the affine step from `Profile.advance`. -/
def Line.update (l : Line) (j x : ℕ) : ℕ :=
  let c := 6^j * (l.p + l.q)
  let d := 3^j * l.q
  (2 * (c - d) * x + 2 * l.h * scale + (d - l.q) * 230258509299404565) / (2 * c)

private theorem update_le {l : Line} (h : l.Valid) {n : ℕ} [NeZero n] {x : ℕ}
    (hx : asReal x ≤ log (k n)) (j : ℕ) : asReal (l.update j x) ≤ log (k (n + 1)) := by
  let c := 6^j * (l.p + l.q)
  let d := 3^j * l.q
  let a := 230258509299404565
  have hd : d ≤ c := Nat.mul_le_mul (pow_le_pow_left' (by decide) _) (by omega)
  have hq : l.q ≤ d := Nat.le_mul_of_pos_left _ (by positivity)
  have e : 2*c*l.update j x + 2*d*x + l.q*a ≤ 2*c*x + 2*l.h*scale + d*a := by
    calc
      _ ≤ 2*(c-d)*x + 2*l.h*scale + (d-l.q)*a + 2*d*x + l.q*a :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_div_le _ _) _) _
      _ = 2*((c-d)+d)*x + 2*l.h*scale + ((d-l.q)+l.q)*a := by ring
      _ = _ := by rw [Nat.sub_add_cancel hd, Nat.sub_add_cancel hq]
  apply shift (a := (a : ℝ)) scale_pos
    (by norm_num [a, scale]; linarith only [PreciseLog.ten])
    (Nat.cast_nonneg l.p) (Nat.cast_nonneg l.q) (by exact_mod_cast h.1) h.2 j n hx
  unfold c d at e
  exact_mod_cast e

/-- Only the index and depth are needed. A missing profile gives the
monotonicity bound. -/
def advance (x : ℕ) (m : Move) : ℕ :=
  if h : m.index < lines.length then lines[m.index].update m.depth x else x

theorem fold_le (ms : List Move) {n x : ℕ} (hn : 0 < n) (hx : asReal x ≤ log (k n)) :
    asReal (ms.foldl advance x) ≤ log (k (n + ms.length)) := by
  induction ms generalizing n x with
  | nil => simpa using hx
  | cons m ms ih =>
    have : NeZero n := ⟨hn.ne'⟩
    rw [List.foldl_cons, List.length_cons, show n + (ms.length + 1) = n + 1 + ms.length by omega]
    apply ih (by omega)
    unfold advance
    split
    next h => exact update_le (valid _ (List.getElem_mem h)) hx _
    exact hx.trans (log_le_log (k_pos n) (k_mono_step n))

def logFloor (n : ℕ) : ℕ :=
  min ((moves.take (n - 4)).foldl advance 89251882268230739) (4 * scale)

theorem logFloor_le {n : ℕ} (hn : 4 ≤ n) : asReal (logFloor n) ≤ log (k n) := by
  have seed : asReal 89251882268230739 ≤ log (k 4) := by
    have h := PreciseLog.lower 2441271042380505 (10^15) 89251882268230739 (by decide +kernel)
    have e := four_refined
    norm_num [asReal, scale] at h e ⊢
    exact h.trans (log_le_log (by norm_num) e.le)
  have h := fold_le (moves.take (n - 4)) (by decide : 0 < 4) seed
  have len : 4 + (moves.take (n - 4)).length ≤ n := by
    have := List.length_take_le (n - 4) moves
    omega
  refine le_trans ?_ (h.trans (log_le_log (k_pos _) (k_mono (by omega) len)))
  exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_left _ _) scale_pos.le

end Ladder

/-- Strict lower endpoints in units of 10⁻¹⁵. -/
def preciseDigits (n : ℕ) : ℕ :=
  if n = 4 then 2441271042380505 else (lo (Ladder.logFloor n) * 10^15 - 1) / den

theorem precise_lower {n : ℕ} (hn : 4 ≤ n) : (preciseDigits n : ℝ) / 10^15 < k n := by
  have : NeZero n := ⟨by omega⟩
  unfold preciseDigits
  split
  next h =>
    subst n
    have h := four_refined
    norm_num at h ⊢
    exact h
  have h := (exp_bounds (Ladder.logFloor n) (min_le_right _ _)).1.trans
    ((le_log_iff_exp_le (k_pos n)).mp (Ladder.logFloor_le hn))
  by_cases e : lo (Ladder.logFloor n) = 0
  · simpa [e] using k_pos n
  refine lt_of_lt_of_le ?_ h
  rw [div_lt_div_iff₀ (by norm_num) den_pos]
  exact_mod_cast (Nat.div_mul_le_self _ den).trans_lt
    (Nat.sub_lt (Nat.mul_pos (Nat.pos_of_ne_zero e) (by decide)) (by decide))

/-- Both columns of `bounds.csv` at the same scale, with strict inequalities. -/
theorem precise_interval {n : ℕ} (hn : 4 ≤ n) :
    (preciseDigits n : ℝ) / 10^15 < k n ∧ k n < (upperDigits n : ℝ) / 10^15 :=
  ⟨precise_lower hn, upper_table hn⟩

namespace Ladder

-- Check the comparisons in one pass, without recomputing 508 prefixes.
private def improves (x : ℕ) : List Move → Bool
  | [] => true
  | m :: ms =>
    let y := advance x m
    decide (m.printed * 10^6 < (lo (min y (4 * scale)) * 10^15 - 1) / den) && improves y ms

private lemma improves_at {x : ℕ} {ms : List Move} (h : improves x ms = true)
    {i : ℕ} (hi : i < ms.length) :
    ms[i].printed * 10^6 <
      (lo (min ((ms.take (i + 1)).foldl advance x) (4 * scale)) * 10^15 - 1) / den := by
  induction ms generalizing i x with
  | nil => simp at hi
  | cons m ms ih =>
    rw [improves, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih h.2 (by simpa using hi)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem improves_all : improves 89251882268230739 moves = true := by decide +kernel

end Ladder
open Ladder

/-- The new lower endpoint strictly improves the old one on all 509 rows. -/
theorem precise_improves {n : ℕ} (hn : 4 ≤ n) (hle : n ≤ 512) :
    lowerDigits n * 10^6 < preciseDigits n := by
  by_cases h : n = 4
  · subst n; norm_num [lowerDigits, preciseDigits]
  have hi : n - 5 < moves.length := by rw [Ladder.length]; omega
  rw [lowerDigits, ite_eq_right h, List.getD_eq_getElem _ _ hi, preciseDigits, ite_eq_right h,
    logFloor, show n - 4 = n - 5 + 1 by omega]
  exact improves_at improves_all hi

end Shannon.Complete
