module

public import F7.Rows

/-!
# Price comparisons

Expressions use addition for ordered alternatives and multiplication
for independent choices. A digit contributes δ. The first 15 variables
price states and deferred decisions. Variable 15 prices one parameter
in its own digit. Variables 16 through 20 will price control budgets.
-/

@[expose] public section
namespace Shannon.Seven

inductive E where
  | zero
  | one
  | digits (n : ℕ)
  | var (i : ℕ)
  | add (a b : E)
  | mul (a b : E)

instance : Zero E := ⟨.zero⟩
instance : One E := ⟨.one⟩
instance : Add E := ⟨.add⟩
instance : Mul E := ⟨.mul⟩

namespace E

def total {α : Type} (l : List α) (f : α → E) : E :=
  l.foldr (fun i t => f i + t) 0

noncomputable def eval (v : ℕ → ℝ) : E → ℝ
  | .zero => 0
  | .one => 1
  | .digits n => δ ^ n
  | .var i => v i
  | .add a b => a.eval v + b.eval v
  | .mul a b => a.eval v * b.eval v

variable {v : ℕ → ℝ}

@[simp] lemma eval_add (a b : E) : (a+b).eval v = a.eval v + b.eval v := rfl
@[simp] lemma eval_mul (a b : E) : (a*b).eval v = a.eval v * b.eval v := rfl
@[simp] lemma eval_digits (n : ℕ) : (digits n).eval v = δ ^ n := rfl
@[simp] lemma eval_var (i : ℕ) : (var i).eval v = v i := rfl
@[simp] lemma eval_zero : eval v 0 = 0 := rfl
@[simp] lemma eval_one : eval v 1 = 1 := rfl

lemma eval_total {α : Type} (l : List α) (f : α → E) :
    (total l f).eval v = (l.map fun i => (f i).eval v).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (f a + total l f).eval v = _
    rw [eval_add, ih, List.map_cons, List.sum_cons]

theorem nonneg (hv : ∀ i, 0 < v i) (a : E) : 0 ≤ a.eval v := by
  induction a with
  | zero => exact le_rfl
  | one => exact zero_le_one
  | digits n => exact (pow_pos δ_pos n).le
  | var i => exact (hv i).le
  | add _ _ h g => exact add_nonneg h g
  | mul _ _ h g => exact mul_nonneg h g

end E

structure Rule where
  input : List ℕ
  output : E

def Rule.Holds (R : Rule) (v : ℕ → ℝ) : Prop :=
  R.output.eval v ≤ (R.input.map v).prod

def parameters : Set Word := {w | ∃ r : ℕ, r < 5 ∧ w = [↑r]}

noncomputable def prices (M : Market) (X : ℕ → ℝ) (i : ℕ) :=
  if i < 15 then M.price (pool i)
  else if i = 15 then M.price parameters
  else if i < 21 then X i else 1

variable {M : Market} {X : ℕ → ℝ} {i : ℕ}

lemma price_pool (h : i < 15) : prices M X i = M.price (pool i) :=
  ite_eq_left h
lemma price_state (h : i < 12) : prices M X i = M.price (state i) :=
  (price_pool (by omega)).trans (congrArg M.price (pool_eq h))
lemma price_param : prices M X 15 = M.price parameters := rfl
lemma price_budget (lo : 16 ≤ i) (hi : i ≤ 20) : prices M X i = X i := by
  simp [prices, show ¬ i < 15 by omega, show i ≠ 15 by omega, show i < 21 by omega]

theorem prices_pos (M : Market) (h : ∀ i, 16 ≤ i → i ≤ 20 → 0 < X i) (i : ℕ) :
    0 < prices M X i := by
  unfold prices
  split
  · exact pool_pos _ ‹_›
  split
  · exact M.pos ⟨_, 0, by decide, rfl⟩
  split
  · exact h i (by omega) (by omega)
  · exact one_pos

open E in
def ordinary (i : ℕ) : Rule :=
  ⟨[i], total (labels i) fun k => var (row i k).j * digits (row i k).p.length⟩

end Shannon.Seven
