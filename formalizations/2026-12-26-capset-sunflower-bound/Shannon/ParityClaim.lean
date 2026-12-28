module

public import Shannon.ParityFlow

@[expose] public section

/-!
# Normalized prices for parity classes

A claim at level l is witnessed on a sequence of boards with l blocks
of n ordered sites each. Its price is normalized by the limiting cost
of these blocks. Different witnesses may use different proofs on the
same board. At level zero the claim also gives a finite comparison.
-/

noncomputable section
namespace Shannon.Parity
open Tensor Target Region Filter
open scoped Topology

variable {T : Graph} {V : Global T} {D : Board} {J : Mask} {w l : ℕ}
  {B : Block} {k : Digit} {a b : ℝ}

structure Claim (V : Global T) (D : Board) (w : ℕ) (B : Block) (J : Mask)
    (k : Digit) (l : ℕ) (a : ℝ) : Prop where
  small : ∀ i ∈ J, i < w
  pos : 0 < a
  base : l = 0 → Price V D J k a
  limit : ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 (a / B.q^l)) ∧
    ∀ᶠ n in atTop, Price V (pad w D (B.ratio V n)) (span w J (l*n)) k (f n)

namespace Claim

lemma start (hw : ∀ i ∈ J, i < w) (h : Price V D J k a) :
    Claim V D w B J k 0 a := by
  refine ⟨hw,h.pos,fun _ => h,fun _ => a,by simp,?_⟩
  refine Eventually.of_forall fun n => ?_
  simpa only [zero_mul,span_zero,old_price hw] using h

lemma weaken (h : Claim V D w B J k l a) (hb : 0 < b) (e : b ≤ a) :
    Claim V D w B J k l b := by
  rcases e.eq_or_lt with rfl | he
  · exact h
  have hq := pow_pos B.pos l
  obtain ⟨f,hf,F⟩ := h.limit
  refine ⟨h.small,hb,fun eq => down (h.base eq) hb e,fun _ => b/B.q^l,
    tendsto_const_nhds,?_⟩
  filter_upwards [F,hf.eventually (lt_mem_nhds (div_lt_div_of_pos_right he hq))] with n hn g
  exact down hn (div_pos hb hq) (le_of_lt g)

lemma close (X : Claim V D w B J 1 l a) (Y : Claim V D w B J 2 l b) :
    A V (B.q^l) a b ≤ bill V D J := by
  obtain ⟨f,hf,F⟩ := X.limit
  obtain ⟨g,hg,G⟩ := Y.limit
  have hq := pow_pos B.pos l
  have ha : Tendsto (fun n => A V 1 (f n) (g n)) atTop (𝓝 (A V 1 (a/B.q^l) (b/B.q^l))) := by
    apply signed.tendsto_price
    · filter_upwards [F,G] with n hn hm i
      fin_cases i
      · exact zero_le_one
      · exact hn.pos.le
      · exact hm.pos.le
    · intro i
      fin_cases i
      · exact tendsto_const_nhds
      · exact hf
      · exact hg
  have h := le_of_tendsto_of_tendsto ha (((B.cost V).pow l).const_mul (bill V D J)) (by
    filter_upwards [F,G,eventually_gt_atTop 0] with n hn hm hp
    have z := Parity.close hn hm
    rw [Block.ratio,pad_bill V D X.small (mul_pos (B.step_pos hp) (width_pos V)),pow_mul'] at z
    exact z)
  have hs : A V (B.q^l) a b = B.q^l*A V 1 (a/B.q^l) (b/B.q^l) := by
    unfold A
    rw [← signed.scale V _ hq.le]
    congr 1
    funext i
    fin_cases i <;> simp [mul_div_cancel₀ _ hq.ne']
  rw [hs]
  apply (mul_le_mul_of_nonneg_left h hq.le).trans
  rw [inv_pow,mul_left_comm,mul_inv_cancel₀ hq.ne',mul_one]

end Claim
end Shannon.Parity
