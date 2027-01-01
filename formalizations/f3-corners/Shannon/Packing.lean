module

public import Shannon.CRT

@[expose] public section

/-!
# A dot product by a single integer multiplication

Fifteen coefficients represent a bivariate polynomial of degree four.
Space the integers 320 bits apart, reversing the second vector. The
middle digit of the product is the required scalar product. The bound
below prevents carries into or out of that digit.
-/

namespace Shannon.TernaryCorner.Packing
open Finset

abbrev K := Fin 15
def D : ℕ := (2^160)^2

def collect (f : ℕ → ℕ) := Fold.run f 0 15
theorem collect_eq (f) : collect f = ∑ i : K, f i.val := by
  simp only [collect,Fold.run_eq,zero_add,Fin.sum_univ_eq_sum_range]

def forward (f : ℕ → ℕ) := collect fun i => Nat.mul (f i) (Nat.pow D i)
def reverse (f : ℕ → ℕ) := collect fun i => Nat.mul (f i) (Nat.pow D (Nat.sub 14 i))
def dot (f g : ℕ → ℕ) := Nat.mod (Nat.div (Nat.mul (forward f) (reverse g)) (Nat.pow D 14)) D

private theorem carry {a : K → K → ℕ} (h : ∀ i j, a i j ≤ 2^16 * (2 * Quad.scale^4)) :
    ((∑ i, ∑ j, a i j * D^(i.val + (14-j.val))) / D^14) % D = ∑ i, a i i := by
  let lo (i j : K) := if i < j then a i j * D^(i.val + (14-j.val)) else 0
  let hi (i j : K) := if j < i then a i j * D^(i.val-j.val-1) else 0
  have hp : 0 < D := by decide +kernel
  have hl : (∑ i, ∑ j, lo i j) < D^14 := by
    have small (i j) : lo i j ≤ 2^16 * (2 * Quad.scale^4) * D^13 := by
      dsimp [lo]
      split
      · rename_i v
        have : i.val < j.val := v
        exact Nat.mul_le_mul (h i j) (Nat.pow_le_pow_right hp (by omega))
      · exact Nat.zero_le _
    apply lt_of_le_of_lt (sum_le_sum fun i _ => sum_le_sum fun j _ => small i j)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    decide +kernel
  have hm : ∑ i, a i i < D := by
    apply lt_of_le_of_lt (sum_le_sum fun i _ => h i i)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    decide +kernel
  have s (i j : K) : a i j * D^(i.val + (14-j.val)) =
      lo i j + D^14 * ((if j = i then a i j else 0) + D * hi i j) := by
    rcases lt_trichotomy i j with e|e|e
    · simp [lo,hi,e,e.not_gt,e.ne']
    · subst j
      simp [lo,hi,show i.val + (14-i.val) = 14 by omega,mul_comm]
    · have : j.val < i.val := e
      simp only [lo,hi,ite_eq_right e.not_gt,ite_eq_left e,ite_eq_right e.ne,zero_add]
      rw [show i.val + (14-j.val) = 14+(1+(i.val-j.val-1)) by omega,
        pow_add,pow_add,pow_one]
      ac_rfl
  simp only [s,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true]
  rw [Nat.add_mul_div_left _ _ (pow_pos hp _),Nat.div_eq_of_lt hl,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm]

theorem dot_eq (f g : ℕ → ℕ) (h : ∀ i j : K, f i.val * g j.val ≤ 2^16 * (2 * Quad.scale^4)) :
    dot f g = ∑ i : K, f i.val * g i.val := by
  suffices u : forward f * reverse g =
      ∑ i : K, ∑ j : K, f i.val * g j.val * D^(i.val + (14-j.val)) by
    change forward f * reverse g / D^14 % D = _
    rw [u]
    exact carry (a := fun i j => f i.val * g j.val) h
  unfold forward reverse
  rw [collect_eq,collect_eq,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  change f i.val * D^i.val * (g j.val * D^(14-j.val)) = _
  rw [pow_add]
  ac_rfl

end Shannon.TernaryCorner.Packing
