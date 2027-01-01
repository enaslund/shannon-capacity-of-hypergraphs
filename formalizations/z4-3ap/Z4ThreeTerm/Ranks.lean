module

public import Z4ThreeTerm.Growth
public import Mathlib.Data.Fintype.BigOperators

/-!
# Counting words of a given rank

Suppose that on each block a midpoint can only increase the rank, and
must increase it if the endpoints differ. All words of any one total
rank then give a progression-free set. We count them by evaluating a
generating function at an integer large enough to avoid carries.
-/

@[expose] public section

namespace Z4ThreeTerm.Ranks
open Finset

variable {α : Type} [Fintype α] {m d b : ℕ}

def total (w : α → ℕ) (a : Fin m → α) := ∑ i, w (a i)

def slice (w : α → ℕ) (m j : ℕ) :=
  univ.filter fun a : Fin m → α => total w a = j

/-- Each slice gives a set in dimension `m * d` of exactly its own cardinality. -/
theorem slice_le (f : α → Fin d → ZMod 4) (w : α → ℕ)
    (step : ∀ x y z, f x + f z = f y + f y → w x ≤ w y ∧ (w x = w y → x = z))
    (m j : ℕ) : (slice w m j).card ≤ r (m * d) := by
  let point (a : slice w m j) (i : Fin (m * d)) :=
    let p : Fin m × Fin d := finProdFinEquiv.symm i
    f (a.val p.1) p.2
  have sep (a u c : slice w m j) (he : point a + point c = point u + point u) : a = c := by
    have h (i : Fin m) : w (a.val i) ≤ w (u.val i) ∧ (w (a.val i) = w (u.val i) →
        a.val i = c.val i) := by
      apply step
      funext t
      simpa only [Pi.add_apply, point, Equiv.symm_apply_apply] using
        congrFun he (finProdFinEquiv (i, t))
    have eq : total w a.val = total w u.val :=
      (mem_filter.mp a.property).2.trans (mem_filter.mp u.property).2.symm
    exact Subtype.ext (funext fun i => (h i).2
      ((sum_eq_sum_iff_of_le (s := univ) (fun t _ => (h t).1)).mp eq i (mem_univ _)))
  obtain ⟨s, hs, es⟩ := exists_free point sep
  simpa [es] using hs.card_le

/-- The number of possible rank sums grows only linearly with the block count. -/
theorem all_slices (w : α → ℕ) {k n : ℕ} (hw : ∀ a, w a ≤ k)
    (h : ∀ j, (slice w m j).card ≤ n) : Fintype.card α ^ m ≤ (m * k + 1) * n := by
  have hto : Set.MapsTo (total (m := m) w) (↑(univ : Finset (Fin m → α)))
      (↑(range (m * k + 1))) := by
    intro a _
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    exact (sum_le_sum (s := univ) (fun (i : Fin m) _ => hw (a i))).trans_eq (by simp)
  calc
    _ = (univ : Finset (Fin m → α)).card := by simp
    _ = ∑ j ∈ range (m * k + 1), (slice w m j).card := card_eq_sum_card_fiberwise hto
    _ ≤ ∑ _ ∈ range (m * k + 1), n := sum_le_sum fun j _ => h j
    _ = _ := by simp

/-- In base b, a sum of fewer than b powers of b records multiplicities.
The terms of lower degree contribute less than b^j. -/
theorem read_digit (w : α → ℕ) (hb : Fintype.card α < b) (j : ℕ) :
    (∑ x, b ^ w x) / b ^ j % b = (univ.filter fun x => w x = j).card := by
  let lo (x : α) := if w x < j then b ^ w x else 0
  let hi (x : α) := if j < w x then b ^ (w x - (j + 1)) else 0
  have pos : 0 < b := Nat.zero_lt_of_lt hb
  have low : ∑ x, lo x < b ^ j := by
    cases j with
    | zero => simp [lo]
    | succ k =>
      have bound (x : α) : lo x ≤ b ^ k := by
        dsimp [lo]
        split
        · exact Nat.pow_le_pow_right pos (by omega)
        · exact Nat.zero_le _
      rw [Nat.pow_succ']
      have e := sum_le_card_nsmul univ lo (b ^ k) (fun x _ => bound x)
      rw [card_univ, smul_eq_mul] at e
      exact e.trans_lt (Nat.mul_lt_mul_of_pos_right hb (pow_pos pos _))
  have split : ∑ x, b ^ w x = (∑ x, lo x) +
      b ^ j * ((∑ x, if w x = j then 1 else 0) + b * ∑ x, hi x) := by
    rw [mul_add, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rcases lt_trichotomy (w x) j with lt | eq | gt
    · simp [lo, hi, lt, lt.ne, lt.not_gt]
    · simp [lo, hi, eq]
    · simp only [lo, hi, ite_eq_right gt.not_gt, ite_eq_right gt.ne', ite_eq_left gt, zero_add,
        mul_zero, ← mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_of_le gt]
  have small : (univ.filter fun x => w x = j).card < b :=
    (card_filter_le _ _).trans_lt (by rwa [card_univ])
  rw [split, Nat.add_mul_div_left _ _ (pow_pos pos _), Nat.div_eq_of_lt low, zero_add,
    Nat.add_mul_mod_self_left, sum_boole, Nat.cast_id, Nat.mod_eq_of_lt small]

/-- The j-th digit of the m-th power counts words of total rank j. -/
theorem coefficient (w : α → ℕ) (hb : Fintype.card α ^ m < b) (j : ℕ) :
    (∑ a, b ^ w a) ^ m / b ^ j % b = (slice w m j).card := by
  classical
  have expand : (∑ a, b ^ w a) ^ m = ∑ x : Fin m → α, b ^ total w x := by
    calc
      _ = ∏ _ : Fin m, ∑ a, b ^ w a := by simp
      _ = ∑ x : Fin m → α, ∏ i, b ^ w (x i) := Fintype.prod_sum fun (_ : Fin m) a => b ^ w a
      _ = _ := by simp only [prod_pow_eq_pow_sum, total]
  rw [expand]
  exact read_digit (total (m := m) w) (by simpa using hb) j

/-- Read digit j in base 2^k. Before the final squaring, discard digits above
j since they do not affect the answer. -/
theorem read_square (a k m j : ℕ) :
    a ^ (m * 2) / (2 ^ k) ^ j % 2 ^ k =
      (((a ^ m &&& (2 ^ (k * (j + 1)) - 1)) ^ 2 >>> (k * j)) &&& (2 ^ k - 1)) := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod, pow_mul 2 k, pow_mul 2 k, pow_mul a m,
    ← Nat.mod_mul_right_div_self, ← pow_succ, Nat.pow_mod _ 2,
    pow_succ (2 ^ k) j, Nat.mod_mul_right_div_self]

end Z4ThreeTerm.Ranks
