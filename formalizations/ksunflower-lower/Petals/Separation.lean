module

public import Petals.Capped

/-! # A collision of output ranks forces agreement on the last block -/

@[expose] public section
noncomputable section
namespace Shannon.Petals.Block
open Finset Real

variable {ι : Type} {m : ℕ} {K : ℝ} {s : Finset ι} {μ R : ι → ℝ}
  {Z : ι → Word m} {a : ι}

def Fits (s : Finset ι) (μ : ι → ℝ) (Z : ι → Word m) : Prop :=
  ∀ j, (∀ i ∈ s, Z i j = true) ∨ (∑ i ∈ s, if Z i j then μ i else 0) ≤ 1

lemma lost {b : ℝ} (hb : 0 ≤ b) (ha : a ∈ s) (hw : Fits s μ Z)
    (I : Finset (Fin m)) (hu : ∀ j ∉ I, Z a j = false → ∀ i ∈ s, Z i j = false) :
    (∑ i ∈ s, μ i * loss b (Z a) (Z i)) ≤ mass b (Z a) I := by
  simp only [loss, mul_sum]
  rw [sum_comm]
  unfold mass
  rw [← sum_subset (subset_univ I) (f := fun j =>
    ∑ i ∈ s, μ i * (if Z i j then b^j.val * zeroBit (Z a j) else 0)) (by
      intro j _ hj
      cases h : Z a j with
      | true => simp [zeroBit]
      | false => exact sum_eq_zero fun i hi => by simp [hu j hj h i hi])]
  apply sum_le_sum
  intro j _
  cases e : Z a j with
  | true => simp [zeroBit]
  | false =>
    have ht := (hw j).resolve_left fun h => by simpa [e] using h a ha
    simpa [zeroBit, sum_mul, ite_mul] using mul_le_mul_of_nonneg_right ht (pow_nonneg hb j.val)

private lemma gain_sum {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hk0 : 0 ≤ K) (hm : ∀ i ∈ s, 0 < μ i) (hk : ∑ i ∈ s, μ i = K)
    {j : Fin m} (hj : (∑ i ∈ s, if Z i j then μ i else 0) ≤ 1) :
    b^j.val*(K-1) ≤ ∑ i ∈ s, μ i * (b^j.val * zeroBit (Z i j)) ∧
    (∑ i ∈ s, μ i * (b^j.val * zeroBit (Z i j))) ≤ K := by
  have h₀ : 0 ≤ ∑ i ∈ s, if Z i j then μ i else 0 :=
    sum_nonneg fun i hi => ite_nonneg (hm i hi).le le_rfl
  have e : (∑ i ∈ s, μ i * (b^j.val * zeroBit (Z i j))) =
      b^j.val * (K - ∑ i ∈ s, if Z i j then μ i else 0) := by
    conv_rhs => arg 2; arg 1; rw [← hk]
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    cases Z i j <;> simp [zeroBit, mul_comm]
  rw [e]
  have h₁ := pow_nonneg hb j.val
  have h₂ := pow_le_one₀ hb hb1 (n := j.val)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hj h₁]
  · linarith only [mul_nonneg h₁ h₀, mul_le_mul_of_nonneg_right h₂ hk0]

/-- A varying column carries a large gain for some row. All losses
of this row are charged to the strict prefix before that column. -/
lemma differing {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hm : ∀ i ∈ s, 0 < μ i) (hk : ∑ i ∈ s, μ i = K) (hw : Fits s μ Z)
    (bad : ∃ i ∈ s, ∃ d ∈ s, Z i ≠ Z d) :
    ∃ a ∈ s, ∃ j : Fin m,
      (∑ i ∈ s, μ i * loss b (Z a) (Z i)) ≤ mass b (Z a) (Ioi j) ∧
      (∀ i ∈ s, 0 ≤ b^j.val * zeroBit (Z i j) ∧
        b^j.val * zeroBit (Z i j) ≤ loss b (Z i) (Z a)) ∧
      b^j.val*(K-1) ≤ ∑ i ∈ s, μ i * (b^j.val * zeroBit (Z i j)) ∧
      (∑ i ∈ s, μ i * (b^j.val * zeroBit (Z i j))) ≤ K := by
  classical
  let D := univ.filter fun j => (∃ a ∈ s, Z a j = true) ∧ ∃ d ∈ s, Z d j = false
  have hd : D.Nonempty := by
    obtain ⟨i,hi,d,hd,ne⟩ := bad
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
    refine ⟨j, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    cases ei : Z i j <;> cases ed : Z d j <;> simp [ei,ed] at hj
    · exact ⟨⟨d,hd,ed⟩,i,hi,ei⟩
    · exact ⟨⟨i,hi,ei⟩,d,hd,ed⟩
  let j := D.min' hd
  obtain ⟨⟨a,ha,haj⟩,d,hd',hdj⟩ := (mem_filter.mp (D.min'_mem hd)).2
  change Z a j = true at haj
  change Z d j = false at hdj
  have ht := lost hb ha hw (Ioi j) (by
    intro l hl h₀ i hi
    rw [mem_Ioi, not_lt] at hl
    by_contra! h₁
    have h₂ : l ∈ D := mem_filter.mpr ⟨mem_univ _,⟨i,hi,by simpa using h₁⟩,a,ha,h₀⟩
    have heq : l = j := le_antisymm hl (D.min'_le l h₂)
    simp [heq, haj] at h₀)
  let g (i : ι) := b^j.val * zeroBit (Z i j)
  have hg (i) (_ : i ∈ s) : 0 ≤ g i ∧ g i ≤ loss b (Z i) (Z a) := by
    refine ⟨mul_nonneg (pow_nonneg hb _) (bit_range _).1, ?_⟩
    unfold loss
    simpa [haj,g] using single_le_sum (f := fun l : Fin m =>
      if Z a l then b^l.val * zeroBit (Z i l) else 0)
      (fun l _ => ite_nonneg (mul_nonneg (pow_nonneg hb _) (bit_range _).1) le_rfl)
      (mem_univ j)
  have hk0 : 0 ≤ K := hk ▸ sum_nonneg (fun i hi => (hm i hi).le)
  exact ⟨a,ha,j,ht,hg,gain_sum hb hb1 hk0 hm hk
    ((hw j).resolve_left fun he => by simpa [hdj] using he d hd')⟩

namespace Parameters

variable (P : Parameters K m)

lemma balanced_step (hm : ∀ i ∈ s, 0 < μ i) (hr : ∀ i ∈ s, |R i| ≤ K/36)
    (hz : ∀ i ∈ s, P.Good (Z i)) (h : Balanced K s μ R) (hw : Fits s μ Z) :
    Balanced K s μ (fun i => P.F (Z i) (R i)) := by
  intro a ha l hl hl1
  have ht := lost P.b0 ha hw univ (by simp)
  have hL := ht.trans ((mass_small P.b0 P.b1 _ _).trans P.short)
  have bound : P.q*K - P.M (Z a) - |R a| + ∑ i ∈ s, μ i * loss P.b (Z a) (Z i) ≤ K := by
    unfold q M
    linarith only [ht, mass_center P.balance (Z a), abs_Y_le (b := P.b) (Z a),
      le_abs_self (Y P.b (Z a)), dev_nonneg (b := P.b) (Z a), abs_nonneg (R a),sqrt_nonneg K]
  have hg := P.total hm ha hr hz h hl hl1 (fun _ => 0)
    (fun i _ => ⟨le_rfl, loss_nonneg P.b0 _ _⟩) hL
  simp only [mul_zero, sum_const_zero, add_zero] at hg
  exact hg.trans (add_le_add_left (mul_le_mul_of_nonneg_left bound (sq_nonneg l)) _)

/-- At a last differing site, all but at most one unit of mass gains
the weight of this site. Earlier differences cannot pay for this gain. -/
lemma no_split (hm : ∀ i ∈ s, 0 < μ i) (hk : ∑ i ∈ s, μ i = K)
    (hr : ∀ i ∈ s, |R i| ≤ K/36) (hz : ∀ i ∈ s, P.Good (Z i))
    (h : Balanced K s μ R) (hw : Fits s μ Z)
    (he : ∀ i ∈ s, ∀ d ∈ s, P.F (Z i) (R i) = P.F (Z d) (R d)) :
    ∀ i ∈ s, ∀ d ∈ s, Z i = Z d := by
  by_contra! bad
  obtain ⟨a,ha,j,ht,hg,hg'⟩ := differing P.b0 P.b1 hm hk hw bad
  let g (i : ι) := P.b^j.val * zeroBit (Z i j)
  have hL := ht.trans ((mass_small P.b0 P.b1 _ _).trans P.short)
  have bound := P.total hm ha hr hz h (l := 1) zero_le_one le_rfl g hg hL
  let G := ∑ i ∈ s, μ i * g i
  change P.b^j.val*(K-1) ≤ G ∧ G ≤ K at hg'
  have hK := P.pos
  have h₁ : |R a|/K ≤ 1 := (div_le_iff₀ hK).mpr (by linarith [hr a ha])
  have h₂ : 0 ≤ |R a|/K := by positivity
  have hcap (i) (hi : i ∈ s) :
      μ i * cap 1 (P.F (Z a) (R a) - P.F (Z i) (R i) + (1-|R a|/K)*g i) =
        (1-|R a|/K) * (μ i * g i) := by
    have hu : g i ≤ 1 := (mul_le_of_le_one_right (pow_nonneg P.b0 _) (bit_range _).2).trans
      (pow_le_one₀ P.b0 P.b1)
    have hc := mul_nonneg (sub_nonneg.mpr h₁) (hg i hi).1
    have hc' := (mul_le_of_le_one_left (hg i hi).1 (sub_le_self 1 h₂)).trans hu
    rw [he a ha i hi, sub_self, zero_add, cap, max_eq_left hc, one_pow, one_mul,
      min_eq_right hc', mul_left_comm]
  rw [sum_congr rfl hcap, ← mul_sum, one_pow, one_mul, mul_one] at bound
  have eg : (|R a|/K)*G ≤ |R a| :=
    (mul_le_mul_of_nonneg_left hg'.2 h₂).trans_eq (div_mul_cancel₀ _ hK.ne')
  have es : 1/(3*√K)*G ≤ √K/3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hg'.2,sq_sqrt hK.le]
  have hs : 2 ≤ √K := (le_sqrt (by norm_num) hK.le).mpr (by linarith [P.large])
  have hu : P.q*K + mass P.b (Z a) (Ioi j) ≤ P.b^j.val*K + dev P.b (Z a) :=
    prefix_le P.b0 P.balance _ _
  unfold G at eg es hg'
  unfold M at bound
  linarith only [eg,es,hs,bound,hu,ht,hg'.1,pow_le_one₀ P.b0 P.b1 (n := j.val),
    dev_nonneg (b := P.b) (Z a)]

end Parameters
end Shannon.Petals.Block
