module

public import Shannon.OneMark
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# A supporting plane from one marked letter

Four iterations of the prescribed-row recurrence retain at least 17/50
in each equal-rank block. Testing the one-mark bound with total exceptional
mass 16 and using convexity gives the coefficient 1/16.
-/

noncomputable section
namespace Shannon.Adm.OneMark
open Tensor Layer Partition

variable (V : Global adm)

private lemma next_price (n : ℕ) :
    let x : ℝ := 1/2^(n+2)
    (1-x)*(1+x/2)*activePrice V (lam V) (n+1) +
      ((1-x)*x^2/2) * (1/(2*lam V)) + x^3/2 ≤ activePrice V (lam V) (n+2) := by
  intro x
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ 1 - x := by
    rw [sub_nonneg]
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hp : 0 ≤ activePrice V (lam V) (n+1) := by
    cases n
    · rw [activePrice]
      exact div_nonneg (Target.signed.nonneg _ _) (by norm_num)
    · rw [activePrice]
      exact add_nonneg (Target.signed.nonneg _ _) (by positivity)
  rw [activePrice]
  apply add_le_add_left
  rw [add_comm,← mul_div_assoc,mul_one]
  exact (endpointLaws V).signed_estimate _ _ (by positivity) (by positivity)

private lemma ranks_pay : RankBound V (17/50) := by
  have L := endpointLaws V
  obtain ⟨q,hq,_,hS,hp⟩ := point_max V
  have hq' : lam V ≤ q := by
    linarith [S_est V zero_le_one (le_trans (by norm_num : (0:ℝ) ≤ 1/2) hq)]
  refine Active.rank (fun ι _ => Active.prices ι (hp _ hq') 4) (by decide)
    (by norm_num) (by norm_num) ?_
  have hl : 1/2 ≤ lam V := L.slope_lower
  have hl' := lam_pos V
  have e : 2*(81/100 : ℝ) - lam V ≤ 2*(81/100)^2 * (1/(2*lam V)) := by
    rw [← mul_div_assoc _ 1 (2*lam V),mul_one,le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (lam V - 81/100)]
  have h₁ : 12*(1/(2*lam V)) + (24+12*lam V) ≤ 96*activePrice V (lam V) 1 := by
    rw [activePrice,mul_div_cancel₀ _ (by norm_num : (96:ℝ) ≠ 0),← mul_div_assoc,mul_one]
    exact L.signed_estimate _ _ (by norm_num) (by positivity)
  have h₂ := next_price V 0
  have h₃ := next_price V 1
  have h₄ := next_price V 2
  norm_num only [Nat.reduceAdd, Nat.reducePow] at h₂ h₃ h₄
  linarith only [hl,e,h₁,h₂,h₃,h₄]

private lemma cost (n : ℕ) (hn : 0 < (n:ℝ)) :
    68 / 25 ≤ K V (1/2) (1/2) (16/n) 0 ^ n := by
  have h := price (by norm_num) (ranks_pay V)
    (fun _ : Fin n => 16/(n:ℝ)) (by intro; positivity)
  have t := powers V n (r := 16/n) (by positivity)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ hn.ne'] at h
  linarith

private lemma estimate {s : ℝ} (hs : 0 < s) :
    1 + s/16 ≤ K V (1/2) (1/2) s 0 := by
  obtain ⟨n,h⟩ := exists_nat_gt (16/s)
  have hn := (show 0 < (16:ℝ)/s by positivity).trans h
  let t := (16/(n:ℝ))/s
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : 0 ≤ 1-t := by
    rw [sub_nonneg,div_le_one hs,div_le_iff₀ hn,mul_comm]
    exact ((div_lt_iff₀ hs).mp h).le
  have h₀ : ∀ i, (0:ℝ) ≤ ![1/2,1/2,0,0] i := by
    intro i; fin_cases i <;> norm_num
  have h₁ : ∀ i, 0 ≤ ![1/2,1/2,s,0] i := by
    intro i; fin_cases i <;> norm_num; exact hs.le
  have he : K V (1/2) (1/2) 0 0 ≤ 1 := by
    exact (evenModel.upper V h₀).trans (by norm_num [Fin.sum_univ_succ])
  have hm : K V (1/2) (1/2) (16/n) 0 ≤
      (1-t) * K V (1/2) (1/2) 0 0 + t * K V (1/2) (1/2) s 0 := by
    apply evenModel.mix V h₀ h₁ ht' ht
    intro i
    fin_cases i <;> simp [t,div_mul_cancel₀ _ hs.ne'] <;> linarith
  by_contra! bad
  have bound : K V (1/2) (1/2) (16/n) 0 ≤ Real.exp (1/n) := by
    apply hm.trans
    apply (add_le_add (mul_le_mul_of_nonneg_left he ht')
      (mul_le_mul_of_nonneg_left bad.le ht)).trans
    have e : t*s = 16/n := div_mul_cancel₀ _ hs.ne'
    rw [show (16:ℝ)/n = 16*(1/n) by ring] at e
    linarith only [e,Real.add_one_le_exp (1/(n:ℝ))]
  have g := (cost V n hn).trans (pow_le_pow_left₀ (evenModel.nonneg V _) bound n)
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hn.ne'] at g
  linarith [Real.exp_one_lt_d9]

theorem through : Through V ⟨1,1/16,0⟩ := by
  intro a b c d ha hb hc hd
  change a + 1*b + (1/16)*c + 0*d ≤ _
  rcases hc.eq_or_lt with e|hc
  · subst c
    have h := through_zero V a b 0 d ha hb le_rfl hd
    simpa using (show a+b ≤ K V a b 0 d by
      simpa using (le_trans (le_add_of_nonneg_right (mul_nonneg (lam_pos V).le hd))
        (show a+b+lam V*d ≤ _ by simpa using h)))
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have u : c ≤ K V a b c d := evenModel.lower V ![a,b,c,d] 2
    linarith
  have havg : K V ((a+b)/2) ((a+b)/2) c 0 ≤ K V a b c d := by
    have e : K V ((a+b)/2) ((a+b)/2) c 0 ≤
        (1/2) * K V a b c d + (1/2) * K V b a c d := by
      apply evenModel.mix V _ _ (by norm_num) (by norm_num)
      all_goals intro i; fin_cases i <;> simp <;> linarith
    rw [K_swap V b a] at e
    linarith
  have u := mul_le_mul_of_nonneg_left (estimate V (div_pos hc h)) h.le
  have e : (a+b)*K V (1/2) (1/2) (c/(a+b)) 0 = K V ((a+b)/2) ((a+b)/2) c 0 := by
    rw [K,K,← evenModel.scale V _ h.le]
    congr 1
    funext i
    fin_cases i <;> simp [mul_div_cancel₀ _ h.ne'] <;> ring
  rw [e] at u
  have w := mul_div_cancel₀ c h.ne'
  linarith only [u.trans havg,w]

end Shannon.Adm.OneMark
