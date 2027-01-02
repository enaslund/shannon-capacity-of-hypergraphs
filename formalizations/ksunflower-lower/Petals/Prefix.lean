module

public import Petals.Capacity

/-!
# Weighted prefix deviations

We read a block from the largest index down to zero. The corresponding
site weights increase to one. A two-variable quadratic gives the L²
maximal inequality by induction on the number of bits.
-/

@[expose] public section
noncomputable section
namespace Shannon.Petals.Block
open Finset Real

variable {m : ℕ} {b K : ℝ}

def zeroBit (z : Bool) : ℝ := if z then 0 else 1

def tail (z : Word (m+1)) : Word m := fun i => z i.succ

def mass (b : ℝ) (z : Word m) (I : Finset (Fin m)) : ℝ :=
  ∑ i ∈ I, b ^ i.val * zeroBit (z i)

/-- The centered sum for a block. -/
def Y (b : ℝ) (z : Word m) : ℝ :=
  ∑ i, b ^ i.val * (zeroBit (z i) - 1/2)

/-- The maximum absolute centered sum over prefixes, in end-of-block units. -/
def dev (b : ℝ) : {m : ℕ} → Word m → ℝ
  | 0, _ => 0
  | _+1, z => max |Y b z| (b * dev b (tail z))

/-- The total weight of zero sites lost in a comparison. -/
def loss (b : ℝ) (z w : Word m) : ℝ :=
  ∑ i, if w i then b ^ i.val * zeroBit (z i) else 0

lemma bit_range (a : Bool) : 0 ≤ zeroBit a ∧ zeroBit a ≤ 1 := by
  cases a <;> simp [zeroBit]

lemma abs_Y_le (z : Word m) : |Y b z| ≤ dev b z := by
  cases m with
  | zero => simp [Y, dev]
  | succ m => exact le_max_left _ _

lemma dev_nonneg (z : Word m) : 0 ≤ dev b z := (abs_nonneg _).trans (abs_Y_le z)

lemma Y_cons (z : Word (m+1)) :
    Y b z = zeroBit (z 0) - 1/2 + b * Y b (tail z) := by
  simp only [Y, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
    pow_succ', mul_assoc, ← mul_sum, tail]

lemma mass_cons (z : Word (m+1)) :
    mass b z univ = zeroBit (z 0) + b * mass b (tail z) univ := by
  simp only [mass, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, Fin.val_succ,
    pow_succ', mul_assoc, ← mul_sum, tail]

lemma mass_center (e : b*K + 1/2 = K) (z : Word m) :
    b^m*K + mass b z univ = K + Y b z := by
  induction m with
  | zero => simp [mass, Y]
  | succ m ih =>
    rw [Y_cons, mass_cons, pow_succ']
    linarith only [e, congrArg (b * ·) (ih (tail z))]

lemma prefix_le (hb : 0 ≤ b) (e : b*K + 1/2 = K) (z : Word m) (j : Fin m) :
    b^m*K + mass b z (Ioi j) ≤ b ^ j.val * K + dev b z := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    have h := le_max_right |Y b z| (b * dev b (tail z))
    rw [dev, pow_succ']
    cases j using Fin.cases with
    | zero =>
      rw [show mass b z (Ioi 0) = b * mass b (tail z) univ by
        simp only [mass, Fin.sum_Ioi_zero, Fin.val_succ, pow_succ', mul_assoc, ← mul_sum, tail],
        Fin.val_zero, pow_zero, one_mul]
      have ht := le_trans (le_abs_self _) (abs_Y_le (b := b) (tail z))
      linarith only [h, e, congrArg (b * ·) (mass_center e (tail z)),
        mul_le_mul_of_nonneg_left ht hb]
    | succ j =>
      rw [show mass b z (Ioi j.succ) = b * mass b (tail z) (Ioi j) by
        simp only [mass, Fin.sum_Ioi_succ, Fin.val_succ, pow_succ', mul_assoc, ← mul_sum, tail],
        Fin.val_succ, pow_succ']
      linarith only [h, mul_le_mul_of_nonneg_left (ih (tail z) j) hb]

lemma mass_small (hb : 0 ≤ b) (hb1 : b ≤ 1) (z : Word m) (I : Finset (Fin m)) :
    mass b z I ≤ m := by
  calc
    _ ≤ ∑ _ ∈ I, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      exact (mul_le_of_le_one_right (pow_nonneg hb _) (bit_range _).2).trans (pow_le_one₀ hb hb1)
    _ ≤ m := by
      simpa using (show (I.card : ℝ) ≤ m by exact_mod_cast
        (show I.card ≤ m by simpa using card_le_univ I))

lemma loss_nonneg (hb : 0 ≤ b) (z w : Word m) : 0 ≤ loss b z w := by
  exact sum_nonneg fun i _ => ite_nonneg (mul_nonneg (pow_nonneg hb _) (bit_range _).1) le_rfl

lemma Y_sub (z w : Word m) : Y b z - Y b w = loss b z w - loss b w z := by
  rw [Y, Y, loss, loss, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases e : z i <;> cases h : w i <;> norm_num [zeroBit] <;> ring

lemma dev_sub (hb : 0 ≤ b) (z w : Word m) :
    dev b z - dev b w ≤ loss b z w + loss b w z := by
  induction m with
  | zero => simp [dev,loss]
  | succ m ih =>
    rw [dev,dev]
    apply (max_sub_max_le_max _ _ _ _).trans
    apply max_le
    · apply (abs_sub_abs_le_abs_sub _ _).trans
      rw [Y_sub]
      exact abs_sub_le_iff.mpr ⟨by linarith [loss_nonneg hb w z],
        by linarith [loss_nonneg hb z w]⟩
    · rw [← mul_sub]
      have ht (x y : Word (m+1)) : b * loss b (tail x) (tail y) ≤ loss b x y := by
        unfold loss
        rw [Fin.sum_univ_succ, mul_sum]
        refine le_add_of_nonneg_of_le (by split; exact mul_nonneg (pow_nonneg hb _) (bit_range _).1; exact le_rfl) ?_
        apply sum_le_sum
        intro i _
        cases he : y i.succ <;> simp [he, tail, pow_succ', mul_assoc]
      refine (mul_le_mul_of_nonneg_left (ih (tail z) (tail w)) hb).trans ?_
      rw [mul_add]
      exact add_le_add (ht z w) (ht w z)

private def potential (y a : ℝ) := 4*y^2 + 2*a^2 - 4*a*|y|

private lemma potential_ge (y a : ℝ) : a^2 ≤ potential y a := by
  unfold potential
  nlinarith [sq_nonneg (a - 2*|y|), sq_abs y]

private lemma update (y a : ℝ) :
    potential y (max |y| a) ≤ potential y a := by
  rcases le_total |y| a with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h, potential, potential]
  linarith [sq_nonneg (a - |y|)]

private lemma potential_step (hb : 0 ≤ b) (hb1 : b ≤ 1) (z : Word m) :
    potential (Y b (Fin.cons true z)) (dev b (Fin.cons true z)) +
    potential (Y b (Fin.cons false z)) (dev b (Fin.cons false z)) ≤
      2 * (potential (Y b z) (dev b z) + 1) := by
  have push (a : Bool) : tail (Fin.cons a z) = z := by ext i; simp [tail]
  simp only [dev, Y_cons]
  simp only [Fin.cons_zero, push, zeroBit, Bool.false_eq_true, ↓reduceIte]
  apply (add_le_add (update _ _) (update _ _)).trans
  have h : 2 * (b * |Y b z|) ≤ |0 - 1/2 + b * Y b z| + |1 - 1/2 + b * Y b z| := by
    have g := abs_add_le (0 - 1/2 + b * Y b z) (1 - 1/2 + b * Y b z)
    rw [show (0 - 1/2 + b * Y b z) + (1 - 1/2 + b * Y b z) = 2*(b*Y b z) by ring,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_mul, abs_of_nonneg hb] at g
    exact g
  have u := mul_le_mul_of_nonneg_left h (mul_nonneg hb (dev_nonneg (b := b) z))
  have v := mul_le_mul_of_nonneg_right (pow_le_one₀ hb hb1 (n:=2))
    ((sq_nonneg _).trans (potential_ge (Y b z) (dev b z)))
  unfold potential at *
  linarith only [u,v]

lemma mean_square (hb : 0 ≤ b) (hb1 : b ≤ 1) (m : ℕ) :
    (∑ z : Word m, (dev b z)^2) ≤ 2^m * m := by
  have h (m : ℕ) : (∑ z : Word m, potential (Y b z) (dev b z)) ≤ 2^m * m := by
    induction m with
    | zero => simp [Word, dev, Y, potential]
    | succ m ih =>
      rw [← Equiv.sum_comp (Fin.consEquiv (n := m) (fun _ => Bool))
        (fun z => potential (Y b z) (dev b z)), Fintype.sum_prod_type, Fintype.sum_bool,
        ← sum_add_distrib]
      apply (sum_le_sum fun w _ => potential_step hb hb1 w).trans
      rw [← mul_sum, sum_add_distrib]
      simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_succ, pow_succ]
      linarith
  exact (sum_le_sum fun z _ => potential_ge _ _).trans (h m)

end Shannon.Petals.Block
