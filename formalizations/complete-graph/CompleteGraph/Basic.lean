module

public import Shannon.Target
public import Shannon.SunflowerFamily

@[expose] public section

/-!
# Complete 3-uniform hypergraphs

A weak triple consists of three identical or three different letters.
We use positive alphabet sizes for the valuation, with the extra letter
indexed by zero and the old letters indexed by their successors.
-/

noncomputable section

namespace Shannon.Complete
open Tensor Target Signed
open scoped NNReal

/-- The diagonal together with all edges of the complete 3-graph. -/
def K (n : ℕ) : Weak (Fin n) := fun x y z =>
  (x = y ∧ y = z) ∨ (x ≠ y ∧ y ≠ z ∧ z ≠ x)

theorem diag {n : ℕ} (x : Fin n) : K n x x x := Or.inl ⟨rfl,rfl⟩

/-- The Shannon capacity of the complete 3-graph on n letters. -/
def k (n : ℕ) : ℝ := capacity (K n)

theorem K_three : K 3 = C3 := by
  funext a b c
  apply propext
  revert a b c
  unfold K C3
  decide

theorem k_three : k 3 = capacity C3 := by rw [k, K_three]

theorem one_le_k (n : ℕ) [NeZero n] : 1 ≤ k n := one_le_capacity diag

theorem k_pos (n : ℕ) [NeZero n] : 0 < k n :=
  zero_lt_one.trans_le (one_le_k n)

def graph (n : ℕ) [NeZero n] : Graph :=
  ⟨⟨Fin n, K n, diag, fun _ => 1⟩, (0 : Fin n), by exact zero_lt_one⟩

theorem k_exact {n : ℕ} [NeZero n] (V : Global (graph n)) :
    V.val (graph n) = k n :=
  V.exact_unweighted (fun _ => rfl)

variable {T : Graph} (V : Global T)

theorem k_le (n : ℕ) [NeZero n] : k n ≤ V.val (graph n) :=
  V.dominate (graph n) fun _ => rfl

theorem s_eq (a : ℝ) : S V a 1 = Binary.s V a := congrFun (section_one V) a

theorem s_left (a b : ℝ) : a ≤ S V a b := ordered.lower V ![a,b] 0

theorem s_right (a b : ℝ) : b ≤ S V a b := ordered.lower V ![a,b] 1

theorem s_mono {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hac : a ≤ c) (hbd : b ≤ d) :
    S V a b ≤ S V c d := by
  apply ordered.mono V <;> intro i <;> fin_cases i <;> assumption

theorem s_pair {X Y : Graph} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : a ≤ V.val X) (hy : b ≤ V.val Y) :
    S V a b ≤ V.val (pair true X Y) := by
  rw [ordered_value V _ _ hb, ← Binary.value V (g := sun a.toNNReal b.toNNReal
    (Real.toNNReal_pos.mpr ha)) hb rfl]
  apply V.sun_pair
  · rwa [Real.coe_toNNReal _ ha.le]
  · rwa [Real.coe_toNNReal _ hb.le]

private def extend (n : ℕ) [NeZero n] : Fin n ⊕ Unit → Fin (n+1)
  | .inl i => i.succ
  | .inr _ => 0

private def extendReading (n : ℕ) [NeZero n] :
    Weighted.Reading (pair true (graph n) (atom 1 zero_lt_one)).val (graph (n+1)).val where
  word := extend n
  projects := by
    change ∀ x y z : Fin n ⊕ Unit, K (n+1) (extend n x) (extend n y) (extend n z) → _
    rintro (x|x) (y|y) (z|z) <;>
      simp [extend, K, pair, graph, atom, Weighted.atom, Weighted.pair, eq_comm (a := (0 : Fin (n+1)))]
  weights := by rintro (_|_) <;> rfl

theorem step_price {n : ℕ} [NeZero n] {a : ℝ} (ha : 0 < a) (h : a ≤ V.val (graph n)) :
    S V a 1 ≤ V.val (graph (n+1)) := by
  refine le_trans (s_pair V ha zero_lt_one h ?_) (V.transport _ _ (extendReading n))
  rw [V.atom_value, NNReal.coe_one]

/-- A simultaneous valuation at the next alphabet is an upper bound on
the weighted binary price at the current capacity. -/
theorem step {n : ℕ} [NeZero n] (W : Global (graph (n+1))) :
    S W (k n) 1 ≤ k (n+1) :=
  (step_price W (k_pos n) (k_le W n)).trans_eq (k_exact W)

theorem k_mono_step (n : ℕ) [NeZero n] : k n ≤ k (n+1) := by
  obtain ⟨W⟩ := global_exists (graph (n+1))
  exact (s_left W _ _).trans (step W)

theorem k_mono {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) : k n ≤ k m := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    have : NeZero i := ⟨(hn.trans_le hi).ne'⟩
    exact ih.trans (k_mono_step i)

end Shannon.Complete
