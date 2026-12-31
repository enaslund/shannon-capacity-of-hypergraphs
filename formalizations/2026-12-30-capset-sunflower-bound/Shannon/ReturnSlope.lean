module

public import Shannon.ReturnBlock

import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# A linear price for a returning letter
-/

noncomputable section
namespace Shannon.Layer.Active.Return.Leaf
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

open scoped Fin.CommRing

variable {V : Global cap} {η a b z t : ℝ} {n : ℕ}


variable {c : ℝ}

def Line (V : Global cap) (c : ℝ) : Prop :=
  ∀ a b z t : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ z → 0 ≤ t →
    a+b+z+c*t ≤ alphabet.price V ![a,b,z,t]

private lemma initial (V : Global cap) (a b z t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (ht : 0 ≤ t) : a+b+z ≤ alphabet.price V ![a,b,z,t] := by
  have hw (i) : 0 ≤ ![a,b,z,t] i := by fin_cases i <;> assumption
  have h : (independent (Fin 3)).price V ![a,b,z] ≤ alphabet.price V ![a,b,z,t] :=
    Tags.map_price V hw Fin.castSucc (by intro i; fin_cases i <;> exact le_rfl) (by
      intro i j k _ _ _
      exact (show ∀ i j k : Fin 3, pattern i.castSucc j.castSucc k.castSucc → i=j ∧ j=k by
        decide) i j k)
  rw [independent_price _ _ (by intro i; fin_cases i <;> assumption)] at h
  simpa [Fin.sum_univ_succ,add_assoc] using h

theorem slope (hη : 0 ≤ η) (R : RankBound V η) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (h : 2.718282*c ≤ capacity C3/3*η) : Line V c := by
  intro a b z t ha hb hz ht
  let p := a+b+z
  have hz' : p ≤ alphabet.price V ![a,b,z,t] := initial V a b z t ha hb hz ht
  rcases (show 0 ≤ p by unfold p; positivity).eq_or_lt with hp|hp
  · have low : t ≤ alphabet.price V ![a,b,z,t] := alphabet.lower V ![a,b,z,t] 3
    change p+c*t ≤ _
    rw [← hp,zero_add]
    exact (mul_le_of_le_one_left ht hc').trans low
  rcases (mul_nonneg hc ht).eq_or_lt with e|e
  · rw [← e,add_zero]; exact hz'
  have hcp := pos_of_mul_pos_left e ht
  have htp := pos_of_mul_pos_right e hc
  let n := ⌊p/(c*t)⌋₊
  let m := n+1
  have hm : 0 < (m : ℝ) := by unfold m; positivity
  let d := p/m/c
  have hd : 0 < d := by unfold d; positivity
  have l : d ≤ t := by
    rw [show d = p/m/c from rfl,div_le_iff₀ hcp,div_le_iff₀ hm,mul_comm t,mul_comm _ (m:ℝ)]
    apply (div_le_iff₀ e).mp
    unfold m
    push_cast
    exact le_of_lt (Nat.lt_floor_add_one _)
  have ds : c*d = p/m := mul_div_cancel₀ _ hcp.ne'
  have bound : p+c*d ≤ alphabet.price V ![a,b,z,d] := by
    apply le_of_pow_le_pow_left₀ (show m ≠ 0 by simp [m]) (alphabet.nonneg V _)
    rw [ds,show p+p/m = (1+(1:ℝ)/m)*p by ring,mul_pow]
    have exp : (1+1/(m:ℝ))^m ≤ 2.718282 := by
      refine (pow_le_pow_left₀ (by positivity)
        ((add_comm _ _).le.trans (Real.add_one_le_exp _)) m).trans ?_
      rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hm.ne']
      linarith [Real.exp_one_lt_d9]
    refine (mul_le_mul_of_nonneg_right exp (pow_nonneg hp.le m)).trans
      (le_trans ?_ (power hη R n ha hb hz hd.le))
    have aux : (m:ℝ)*d*c = p := by rw [mul_assoc,mul_comm d,ds,mul_div_cancel₀ _ hm.ne']
    have q := mul_le_mul_of_nonneg_left h (show 0 ≤ (m:ℝ)*d*p^n by positivity)
    change 2.718282*p^(n+1) ≤ capacity C3/3*(η * ((m:ℝ)*(d*p^n)))
    rw [pow_succ]
    linear_combination q - 2.718282*p^n*aux
  have h₁ := div_pos hd htp
  have h₂ := sub_nonneg.mpr ((div_le_one htp).mpr l)
  have mix : alphabet.price V ![a,b,z,d] ≤ d/t*alphabet.price V ![a,b,z,t] +
      (1-d/t)*alphabet.price V ![a,b,z,0] := by
    apply alphabet.mix V _ _ h₁.le h₂
    · intro i; fin_cases i <;> simp [div_mul_cancel₀ _ htp.ne'] <;> linarith
    · intro i; fin_cases i <;> simp [ha,hb,hz,ht]
    · intro i; fin_cases i <;> simp [ha,hb,hz]
  have up : alphabet.price V ![a,b,z,0] ≤ p := by
    have u := alphabet.upper V (w := ![a,b,z,0]) (by intro i; fin_cases i <;> simp [ha,hb,hz])
    simpa [Fin.sum_univ_succ,p,add_assoc] using u
  apply le_of_mul_le_mul_left _ h₁
  rw [mul_add (d/t),← mul_assoc,mul_right_comm (d/t) c,div_mul_cancel₀ _ htp.ne']
  change d/t*p + d*c ≤ _
  linarith only [bound,mix,mul_le_mul_of_nonneg_left up h₂]

end Shannon.Layer.Active.Return.Leaf
