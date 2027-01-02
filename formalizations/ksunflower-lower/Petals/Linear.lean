module

public import Petals.Separation
public import Petals.Intervals

/-!
# A geometric rank for the small values of k

Two ranks in the same interval of length bⁿ are sufficiently close
for the strict-prefix test, with b = 1 − 1/k. This gives a lower bound
of 2b at every k and covers the range before block corrections help.
-/

@[expose] public section
noncomputable section
namespace Shannon.Petals.Block
open Finset

variable {n k : ℕ} {b K : ℝ}

private lemma whole (hb : 0 ≤ b) (e : b*K + 1 = K) (z : Word n) :
    b^n*K + mass b z univ ≤ K := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass_cons,pow_succ']
    linarith only [e, (bit_range (z 0)).2, mul_le_mul_of_nonneg_left (ih (tail z)) hb]

private lemma before (hb : 0 ≤ b) (e : b*K + 1 = K) (z : Word n) (j : Fin n) :
    b^n*K + mass b z (Ioi j) ≤ b^j.val*(K-1) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [pow_succ']
    cases j using Fin.cases with
    | zero =>
      rw [show mass b z (Ioi 0) = b * mass b (tail z) univ by
        simp only [mass, Fin.sum_Ioi_zero, Fin.val_succ, pow_succ', mul_assoc, ← mul_sum, tail],
        Fin.val_zero,pow_zero]
      linarith only [e,mul_le_mul_of_nonneg_left (whole hb e (tail z)) hb]
    | succ j =>
      rw [show mass b z (Ioi j.succ) = b * mass b (tail z) (Ioi j) by
        simp only [mass, Fin.sum_Ioi_succ, Fin.val_succ, pow_succ', mul_assoc, ← mul_sum, tail],
        Fin.val_succ,pow_succ']
      linarith only [mul_le_mul_of_nonneg_left (ih (tail z) j) hb]

private lemma close_code (hb : 0 ≤ b) (hb1 : b ≤ 1) (e : b*k + 1 = k)
    (A : Finset (Word n)) (y : ℝ)
    (h : ∀ z ∈ A, y ∈ Set.Ioc (mass b z univ) (mass b z univ + b^n)) :
    FractionalCode k A := by
  intro ι s Z μ hz hm hk hw
  by_contra! bad
  obtain ⟨a,ha,j,ht,hg,hg',_⟩ := differing hb hb1 hm hk hw bad
  have hs : (∑ i ∈ s, μ i * (b^j.val * zeroBit (Z i j))) <
      ∑ i ∈ s, μ i * (loss b (Z a) (Z i) + b^n) := by
    apply sum_lt_sum_of_nonempty ⟨a,ha⟩
    intro i hi
    apply mul_lt_mul_of_pos_left _ (hm i hi)
    have he : mass b (Z a) univ - mass b (Z i) univ =
        loss b (Z a) (Z i) - loss b (Z i) (Z a) := by
      rw [mass,mass,loss,loss,← sum_sub_distrib,← sum_sub_distrib]
      apply sum_congr rfl
      intro c _
      cases Z i c <;> cases Z a c <;> simp [zeroBit]
    linarith only [he,(hg i hi).2,(h _ (hz i hi)).1,(h _ (hz a ha)).2]
  simp only [mul_add,sum_add_distrib,← sum_mul,hk] at hs
  linarith only [before hb e (Z a) j,hs,ht,hg']

theorem geometric_lower (hk : 1 ≤ k) : 2 - 2/(k:ℝ) ≤ fracSF k 1 1 := by
  classical
  let b := 1 - 1/(k:ℝ)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hK : (0:ℝ) < k := by linarith
  have hb : 0 ≤ b := sub_nonneg.mpr ((div_le_one hK).mpr hk')
  have hb1 : b ≤ 1 := sub_le_self _ (by positivity)
  have e : b*k + 1 = k := by unfold b; field_simp; ring
  rw [show 2 - 2/(k:ℝ) = 2*b by unfold b; ring]
  have hf := zero_le_one.trans (one_le_frac k)
  apply exponential_le (C := k + (1:ℝ)) hf (by positivity)
  intro n hn
  have h := length_sum_le (univ : Finset (Word n)) (lo := fun z => mass b z univ)
    (hi := fun z => mass b z univ + b^n) (by positivity : (0:ℝ) ≤ k+1) (pow_nonneg hf n)
    (fun z _ => by
      refine ⟨sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hb _) (bit_range _).1,
        le_add_of_nonneg_right (by positivity),?_⟩
      linarith only [whole hb e z, pow_le_one₀ hb hb1 (n := n),
        mul_nonneg (pow_nonneg hb n) hK.le])
    (fun y => frac_card_le_pow hn (close_code hb hb1 e _ y fun _ hz => (mem_filter.mp hz).2))
  simpa [Word,mul_pow,mul_comm] using h

end Shannon.Petals.Block
