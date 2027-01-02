module

public import Shannon.Fixed.Rows
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section

/-! # Counting all progressions inside parity classes -/

namespace Shannon.Dyad
open Finset
open scoped BigOperators
noncomputable section

def check {G : Type} [DecidableEq G] (A : Finset G) (x : G) : ℝ :=
  if x ∈ A then 1 else 0

def density {G : Type} [Fintype G] [DecidableEq G] (A : Finset G) := 𝔼 x, check A x

lemma density_eq {G : Type} [Fintype G] [DecidableEq G] (A : Finset G) :
    density A = (A.card : ℝ) / Fintype.card G := by
  rw [density,Fintype.expect_eq_sum_div_card]
  simp [check]

def success {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G) (x y : G) : ℝ :=
  if x ∈ A ∧ y ∈ A ∧ y+y-x ∈ A then 1 else 0

def frequency {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] (A : Finset G) :=
  𝔼 w : G × G, success A w.1 w.2

lemma frequency_nonneg {G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    0 ≤ frequency A := expect_nonneg fun _ _ => by unfold success; split <;> norm_num

variable {m n q : ℕ} [NeZero m] [NeZero q]

lemma density_fibers (A : Finset (Space (q*2) n)) :
    (𝔼 u, density (fiber A u)) = density A := by
  unfold density
  rw [← expect_product',univ_product_univ]
  refine Fintype.expect_equiv splitEquiv _ _ ?_
  intro x
  simp [check,fiber,show splitEquiv x = assemble x.1 x.2 from rfl]

namespace Row
variable {A : Finset (Space (m*2*2) n)}

lemma averaged (h : Safe A) (P : Peak m) (u t : Flags n) (w : Sample m n) :
    (𝔼 d : H m n × H m n, (layout h d.1 d.2).accepted P u t w) =
      mass P.chance w * frequency (fiber A u) := by
  rw [frequency,mul_expect]
  let a := (t,read Triple.a w)
  let c := (u,read Triple.c w)
  let e := (Equiv.addLeft (embed (m*2) t + digit a.2 + digit a.2)).prodCongr
    (Equiv.subRight (digit c.2))
  refine Fintype.expect_equiv e _ _ ?_
  intro d
  change _ = _ * success (fiber A u) (X d.1 a) (Y d.2 c)
  unfold Partition.accepted success
  simp only [kept,a,c,mul_ite,mul_one,mul_zero]

theorem infrequent (hm : ∃ k : ℕ, m*2 = 2^k) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ n, ∀ A : Finset (Space (m*2*2) n), Safe A →
      (𝔼 u, frequency (fiber A u)) ≤ 6*β^n := by
  obtain ⟨P⟩ := exists_peak (NeZero.pos m)
  obtain ⟨Q⟩ := exists_peak (NeZero.pos (m*2))
  obtain ⟨β,hp,hb,hv⟩ := P.exceptional Q
  refine ⟨β,hp,hb,fun n A h => ?_⟩
  have hu := card_space 2 n
  have h₁ : (𝔼 d : H m n × H m n,
      ∑ u, ∑ t, ∑ w, (layout h d.1 d.2).accepted P u t w) ≤
      (2:ℝ)^n * 2^n * (6*β^n) :=
    expect_le univ_nonempty fun d _ => (layout h d.1 d.2).rare P Q hm hu (hv n hu)
  simp only [expect_sum_comm,averaged,← sum_mul,P.chance_total,one_mul,sum_const,card_univ,
    hu,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_sum] at h₁
  rw [Fintype.expect_eq_sum_div_card,hu,Nat.cast_pow,Nat.cast_ofNat,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^n)
  exact h₁.trans_eq (by ring)

end Row
end
end Shannon.Dyad
