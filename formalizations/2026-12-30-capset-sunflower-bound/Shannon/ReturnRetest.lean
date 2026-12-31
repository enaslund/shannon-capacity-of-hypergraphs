module

public import Shannon.ReturnSpare

@[expose] public section

/-!
# A fresh row in the joint test

Write the two activation rows as b and a+b. If b is active after
cutting by a, then both original rows are active. This lets us use
the whole return comparison one rank lower, including its extra
row on flags missed by a. At the preceding rank, missed upper
spaces can be tested again without changing either activation row.
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial Chain Chain.Twin
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m : Finset β} {w : β → ℝ}
  {V : Global cap} {j k n : ℕ} {g l : ℝ}

variable {z y v : ℝ}

private def Together (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (k j : ℕ) (V : Global cap) (g z : ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s m : Finset β⦄ ⦃w : β → ℝ⦄ ⦃n⦄,
    Marked j G L s m → Scope (some k) G L s → (∀ i, 0 ≤ w i) → 1 < n →
    g * (∑ i ∈ s, w i) + z * (∑ i ∈ m, w i) ≤
      𝔼 A : Draw E n, simultaneous V G w L s m (read A)

private lemma sharedRows (H : Bound E k V j g l) :
    Together E k (j+1) V (amount j g l) (payout V j) := by
  intro β G L s m w n h p hw hn
  have t := (basic H (by decide : 0 ≤ 1)).terminal (by decide : 0 ≤ 1)
    h p hw (by decide : 2 < 3)
  rw [Finset.expect_sub_distrib,Fintype.expect_const,le_sub_iff_add_le] at t
  let C (a b : Form E) := cost V G w (keep L s (fun X => hit a X.2 ∧ hit b X.2) ∪
    keep L m (fun X => hit a X.1 ∧ hit b X.1))
  change _ ≤ 𝔼 A : Draw E n, C (read A 0) (read A 1)
  rw [mean_two hn C,Finset.expect_comm,← shear (fun a b => C b a),Finset.expect_comm]
  change _ ≤ 𝔼 A : Draw E 3, trial V G w L s m (flagOne 0) (markOne 0) (read A) at t
  rw [first_row 2 (trial V G w L s m (flagOne 0) (markOne 0))] at t
  refine t.trans (mean_le fun a => ?_)
  let B (b : Form E) := cost V G w (keep L s (fun X => hit b (X.2 ⊓ a.ker)) ∪
    keep L m (fun X => hit b (X.1 ⊓ a.ker)))
  change (𝔼 A : Draw E 2, B (read A 0)) ≤ _
  rw [mean_one (by decide : 1 < 2) (by decide : 0 ≤ 1) B]
  refine mean_le fun b => ?_
  unfold B C
  rw [add_comm b a]
  have both {K : Space E} (e : hit b (K ⊓ a.ker)) : hit b K ∧ hit (a+b) K := by
    refine ⟨e.mono inf_le_left,?_⟩
    obtain ⟨x,hx,t⟩ := hit_iff.mp e
    exact hit_iff.mpr ⟨x,hx.1,by rw [LinearMap.add_apply,t,show a x = 0 from hx.2,zero_add]⟩
  refine cost_mono _ _ _ (Finset.union_subset_union ?_ ?_)
  all_goals exact fun _ e => kept.mpr ⟨(kept.mp e).1,both (kept.mp e).2⟩

private lemma Together.next (H : Together E k j V g z) (B : Together E k (j+1) V y v) :
    Terminal k j V (flagTwo (E := E)) markTwo
      (den j*g + dyad (j+2)*y) (den j*z + dyad (j+1)*v) := by
  intro β G L s m w n h p hw hn
  obtain _|n := n
  · omega
  have t : 1 < n := by omega
  rw [Finset.expect_sub_distrib,Fintype.expect_const,le_sub_iff_add_le]
  change _ ≤ 𝔼 A : Draw E (n+1), trial V G w L s m flagTwo markTwo (read A)
  rw [first_row n (trial V G w L s m flagTwo markTwo)]
  refine le_trans (b := 𝔼 a,
    (y * (∑ i ∈ keep L s (missed a), w i) + v * (∑ i ∈ keep L m (absent a), w i) +
    (g * (∑ i ∈ keep L s (front a), w i) + z * (∑ i ∈ keep L m (front a), w i)))) ?_ ?_
  · rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Finset.expect_add_distrib,
      ← Finset.mul_expect,← Finset.mul_expect,← Finset.mul_expect,← Finset.mul_expect,
      mass_mean w L s front (fun _ hi => prob_hit (h.flags.dims hi).2.1),
      mass_mean w L s missed (fun _ hi => prob_miss (h.flags.dims hi).2.2),
      mass_mean w L m front (fun _ hi => prob_hit (h.dim hi)),
      mass_mean w L m absent (fun _ hi => prob_miss (h.dim hi))]
    unfold den dyad
    exact le_of_eq (by ring)
  refine mean_le fun a => ?_
  have x := H (h.cut a) (p.front h.flags a (subset _ _ _) (fun _ hi => (kept.mp hi).2)) hw t
  have u := B (retryMarks h a) (p.sub (subset _ _ _)) hw t
  refine (add_le_add u x).trans ?_
  rw [← Finset.expect_add_distrib]
  exact mean_le fun A => combine h (p k rfl).1 hw a (read A)

private lemma dropRow (H : Terminal k j V (flagTwo (E := E)) markTwo g z) :
    Together E k (j+1) V g z := by
  intro β G L s m w n h p hw hn
  have e := H h p hw (by omega : 2 < n+1)
  rw [Finset.expect_sub_distrib,Fintype.expect_const,le_sub_iff_add_le] at e
  change _ ≤ 𝔼 A : Draw E (n+1), trial V G w L s m flagTwo markTwo (read A) at e
  rw [first_row n (trial V G w L s m flagTwo markTwo)] at e
  refine e.trans ?_
  refine le_trans ?_ (Fintype.expect_const (ι := Form E) _).le
  refine mean_le fun a => mean_le fun A => cost_mono _ _ _ (Finset.union_subset_union ?_ ?_)
  all_goals
    intro i hi
    obtain ⟨hi,u,v⟩ := kept.mp hi
    exact kept.mpr ⟨hi,u.mono inf_le_left,v.mono inf_le_left⟩

open Filter in
private lemma Together.retry (H : Together E k j V g z) :
    Together E k (j+1) V (den j*g / den (j+1)) z := by
  let d := den j*g / den (j+1)
  have eq : d * (1-dyad (j+2)) = den j*g := div_mul_cancel₀ _ (den_pos _).ne'
  have iter (i : ℕ) : Together E k (j+1) V
      (d * (1-dyad (j+2)^i)) (z * (1-dyad (j+1)^i)) := by
    induction i with
    | zero =>
      intro β G L s m w n _ _ _ _
      simp only [pow_zero,sub_self,mul_zero,zero_mul,add_zero]
      exact mean_nonneg _ fun _ => cost_nonneg _ _ _ _
    | succ i ih =>
      have e := dropRow (H.next ih)
      have h₁ : d * (1-dyad (j+2)^(i+1)) =
          den j*g + dyad (j+2)*(d*(1-dyad (j+2)^i)) := by
        rw [pow_succ]; linear_combination eq
      have h₂ : z * (1-dyad (j+1)^(i+1)) =
          den j*z + dyad (j+1)*(z*(1-dyad (j+1)^i)) := by
        rw [pow_succ,show den j = 1-dyad (j+1) from rfl]; ring
      rw [h₁,h₂]
      exact e
  intro β G L s m w n h p hw hn
  have lim (j : ℕ) := tendsto_pow_atTop_nhds_zero_of_lt_one
    (dyad_pos (j+1)).le (sub_pos.mp (divisor j))
  have y := (((lim (j+1)).const_sub 1).const_mul d).mul_const (∑ i ∈ s, w i)
  have x := (((lim j).const_sub 1).const_mul z).mul_const (∑ i ∈ m, w i)
  have b := le_of_tendsto' (y.add x) (fun i => iter i h p hw hn)
  simpa only [sub_zero,mul_one] using b

lemma retest (H : Bound E k V j g l) (hg : 0 ≤ g) (hl : 0 ≤ l) :
    Plan k (j+1) V (flagTwo (E := E)) markTwo (den (j+1)*amount j g l) (payout V j) := by
  have hp : 0 ≤ amount j g l := mul_nonneg (divisor j).le (add_nonneg
    (mul_nonneg (by have := dyad_pos (j+2); positivity) hg) (mul_nonneg (dyad_pos _).le hl))
  have u := sharedRows H
  have v := u.next u.retry
  let d := den (j+1)*amount j g l / den (j+2)
  have h₁ : den (j+1)*amount j g l + dyad (j+1+2)*d = d := by
    have e : d*(1-dyad (j+1+2)) = den (j+1)*amount j g l :=
      div_mul_cancel₀ _ (den_pos _).ne'
    linear_combination -e
  have h₂ : den (j+1)*payout V j + dyad (j+1+1)*payout V j = payout V j := by
    rw [show den (j+1) = 1-dyad (j+1+1) from rfl]; ring
  rw [h₁,h₂] at v
  have e := Twin.plan v (div_nonneg (mul_nonneg (den_pos _).le hp) (den_pos _).le)
  change Plan _ _ _ _ _ (den (j+1+1) * (_ / _)) _ at e
  rwa [mul_div_cancel₀ _ (den_pos _).ne'] at e

end Shannon.Layer.Active.Return
