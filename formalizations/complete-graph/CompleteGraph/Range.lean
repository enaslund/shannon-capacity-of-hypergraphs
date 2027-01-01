module

public import CompleteGraph.Ladder

@[expose] public section

/-!
# Checking a table of strict decimal lower bounds

After each move we retain the lower logarithm before rounding to
nine places. A separate comparison in the reverse direction certifies
the decimal for that row.
-/

namespace Shannon.Complete.Ladder
open Real Flower.Stream

structure Move where
  index : ℕ
  depth : ℕ
  value : ℕ
  printed : ℕ

def Move.check (m : Move) (lines : List Line) (x : ℕ) : Bool :=
  let u := ratio (10^9) m.printed
  decide (m.index < lines.length ∧ 0 < m.printed ∧ u.loss < u.gain + m.value) &&
    (lines.getD m.index ⟨0,0,0⟩).next m.depth x m.value

def check (lines : List Line) (x : ℕ) : List Move → Bool
  | [] => true
  | m :: ms => m.check lines x && check lines m.value ms

theorem below {n y b : ℕ} [NeZero n] (h : At n y) (hb : 0 < b)
    (e : (ratio (10^9) b).loss < (ratio (10^9) b).gain + y) :
    (b:ℝ)/10^9 < k n := by
  apply (log_lt_log_iff (by positivity) (k_pos n)).mp
  refine lt_of_lt_of_le ?_ h
  rw [log_div (by positivity) (by norm_num),lt_div_iff₀ (by norm_num)]
  have p := ratio_le (by norm_num : 0 < (10:ℕ)^9) hb
  have q : ((ratio (10^9) b).loss:ℝ) < (ratio (10^9) b).gain + (y:ℝ) := by exact_mod_cast e
  norm_num only [precision,Nat.cast_pow,Nat.cast_ofNat] at p q ⊢
  linarith only [p,q]

theorem sound {lines : List Line} (hl : ∀ l ∈ lines, l.Valid)
    {n x : ℕ} (hn : 0 < n) (hx : At n x)
    {ms : List Move} (test : check lines x ms = true) (i : ℕ) (hi : i < ms.length) :
    (ms[i].printed:ℝ)/10^9 < k (n+1+i) := by
  induction ms generalizing n x i with
  | nil => simp at hi
  | cons m ms ih =>
    have : NeZero n := ⟨hn.ne'⟩
    rw [check,Bool.and_eq_true,Move.check,Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨idx,pos,a⟩,b⟩,more⟩ := test
    rw [List.getD_eq_getElem _ _ idx] at b
    have h := (hl _ (List.getElem_mem idx)).step hx b
    cases i with
    | zero =>
      rw [List.getElem_cons_zero,Nat.add_zero]
      exact below h pos a
    | succ i =>
      rw [List.getElem_cons_succ,show n+1+(i+1) = (n+1)+1+i by omega]
      exact ih (by omega) h more i (by simpa using hi)

theorem start (h : 2.441271042 ≤ k 4) : At 4 892518822340623 := by
  have a := LogBounds.lower 2441271042 1000000000 892518822340623 (by decide +kernel)
  have b := log_le_log (by norm_num) h
  unfold At
  norm_num at a b ⊢
  exact a.trans b

end Shannon.Complete.Ladder
