module

public import F7.Controls

/-!
# Five simultaneous control inequalities

End the chain with the digit 1. This costs one digit for the entire
chain and excludes a zero sum at every budget. Divide the price after
n links by the price of 6n free copies. The ambient price now decays
geometrically because each link also has two discounted control digits.

The one-step bound is linear in the five remaining prices. Add the
bounds until the last normalized prices are below the initial ones.
The resulting sums pay for another step at each budget.
-/

@[expose] public section
namespace Shannon.Seven.Control
open Market E
variable (M : Market)

def terminal : Family M where
  A := F
  space := Set.univ
  stable _ _ _ _ := Set.mem_univ _
  part _ := {1}
  sub _ := Set.subset_univ _

def chain : ℕ → Family M
  | 0 => terminal M
  | n+1 => link (chain n)

lemma chain_safe (n : ℕ) : (chain M n).Safe 55 := by
  induction n with
  | zero =>
    intro _ _ _ x y z hx hy hz e
    have hn : ¬ ZeroSum (1 : F) 1 1 := by change ¬ sum0 1 1 1; unfold sum0; decide
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, Set.mem_singleton_iff.mp hz] at e
    exact (hn e).elim
  | succ _ ih => exact safe ih

noncomputable section

def cost := M.price (state 8) ^ 6
def ratio := M.price (Set.univ : Set F) ^ 2
def mass (n h : ℕ) := M.price ((chain M n).part h) / cost M ^ n

lemma cost_pos : 0 < cost M := pow_pos (M.pos (state_nonempty (by decide))) _

lemma ratio_lt : ratio M < 1 := pow_lt_one₀ (M.nonneg _) M.letter (by decide)

lemma initial (h) : mass M 0 h = δ := by
  change M.price ({1} : Set F) / cost M ^ 0 = _
  rw [M.singleton, pow_zero, div_one]
  exact pow_one _

lemma negligible (n h) : mass M n h ≤ ratio M ^ n := by
  have bound : M.price (chain M n).space ≤ ratio M ^ n * cost M ^ n := by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, one_mul]
      exact M.letter.le
    | succ n ih =>
      rw [chain, space_value, pow_succ (ratio M), pow_succ (cost M)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (cost_pos M).le)
        (sq_nonneg _)).trans ?_
      unfold ratio cost
      exact le_of_eq (by ring)
  rw [mass, div_le_iff₀ (pow_pos (cost_pos M) n)]
  exact (M.mono ((chain M n).sub h)).trans bound

lemma step_mass (X : ℕ → ℝ) (n h : ℕ) :
    step (prices M X) (mass M n) h ≤ cost M * mass M (n+1) h := by
  have mul (f v : ℕ → ℝ) (t : ℝ) :
      step v (fun i => f i / t) h = step v f h / t := by
    simp only [step, div_eq_mul_inv, ← mul_assoc, List.sum_map_mul_right]
  have hc := cost_pos M
  unfold mass
  rw [mul]
  refine (div_le_div_of_nonneg_right (step_le (chain_safe M n) X h)
    (pow_pos hc n).le).trans ?_
  rw [chain, pow_succ]
  exact le_of_eq (by field_simp)

def cumulative : ℕ → ℕ → ℝ
  | 0 => mass M 0
  | n+1 => fun i => cumulative n i + mass M (n+1) i

lemma cumulative_pos (n h) : 0 < cumulative M n h := by
  induction n with
  | zero => rw [cumulative, initial]; exact δ_pos
  | succ n ih =>
    rw [cumulative]
    exact add_pos_of_pos_of_nonneg ih (div_nonneg (M.nonneg _) (pow_pos (cost_pos M) _).le)

lemma summed (X : ℕ → ℝ) (n h : ℕ) :
    step (prices M X) (cumulative M n) h + cost M * δ ≤
      cost M * (cumulative M n h + mass M (n+1) h) := by
  have add (f g v : ℕ → ℝ) :
      step v (fun i => f i + g i) h = step v f h + step v g h := by
    simp only [step, mul_add, List.sum_map_add]
  induction n with
  | zero =>
    rw [cumulative, initial, add_comm δ, mul_add]
    exact add_le_add (step_mass M X 0 h) le_rfl
  | succ n ih =>
    rw [cumulative, add, mul_add, add_right_comm]
    exact add_le_add ih (step_mass M X (n+1) h)

def rule (h : ℕ) : Rule :=
  ⟨[h,8,8,8,8,8,8], total (allowed h) fun i => coefficient h i * var (budget i)⟩

lemma rule_of_le (X : ℕ → ℝ) {h : ℕ} (ha : 16 ≤ h) (hb : h ≤ 20)
    (t : step (prices M X) X h ≤ cost M * X h) :
    (rule h).Holds (prices M X) := by
  unfold Rule.Holds rule
  simp only [eval_total, eval_mul, eval_var, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, price_budget ha hb, price_state (by decide : 8 < 12)]
  refine le_trans (le_of_eq (congrArg List.sum (List.map_congr_left ?_))) (t.trans_eq ?_)
  · intro i hi
    have b := bounds (usable hi).1
    rw [price_budget b.2.1 b.2.2.1]
  · unfold cost; ring

theorem prices_exist : ∃ X : ℕ → ℝ, (∀ h, 0 < X h) ∧
    ∀ h, 16 ≤ h → h ≤ 20 → (rule h).Holds (prices M X) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one δ_pos (ratio_lt M)
  refine ⟨cumulative M n, cumulative_pos M n, ?_⟩
  intro h ha hb
  apply rule_of_le M _ ha hb
  have ht := summed M (cumulative M n) n h
  have last : mass M (n+1) h ≤ δ := by
    refine (negligible M _ _).trans ?_
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg (sq_nonneg _) _) (ratio_lt M).le).trans hn.le
  rw [mul_add] at ht
  exact le_of_add_le_add_right (ht.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left last (cost_pos M).le)))

end
end Shannon.Seven.Control
