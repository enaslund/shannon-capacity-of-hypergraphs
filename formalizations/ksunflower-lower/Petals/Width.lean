module

public import Petals.Trace
public import Petals.Intervals

/-!
# How much interval length survives the updates?

Charge an interval of radius at most a its length times K − 30 a.
Contraction of the radius pays for the rank-dependent part of the
slope loss. The remaining cost depends only on the newly chosen block.
-/

@[expose] public section
noncomputable section
namespace Shannon.Petals.Block.Parameters
open Real Finset

variable {K : ℝ} {m N k : ℕ} (P : Parameters K m)

private lemma pay {z : Word m} {a : ℝ} (hz : 0 < P.factor z) (ha : 0 ≤ a) (hu : a ≤ K/36) :
    P.factor z * (K - 30*a) ≤ P.lower z a * (K - 30*(P.q*a + dev P.b z)) := by
  have hK := P.pos
  have hM := P.M_nonneg z
  have hD := dev_nonneg (b := P.b) z
  have hq : 0 ≤ P.q := by linarith [P.q_range.1]
  have h₁ : (3/4:ℝ) * (1/5) ≤ P.q*(1-P.q) :=
    mul_le_mul P.q_range.1 (by linarith [P.q_range.2]) (by norm_num) hq
  have h₂ : 24*dev P.b z + P.M z ≤
      ((144*dev P.b z + 6*P.M z)/K)*(K-30*a) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hK]
    linarith only [mul_le_mul_of_nonneg_left hu hM, mul_le_mul_of_nonneg_left hu hD]
  have h₃ : 0 ≤ ((P.M z + 4*a)/K)*(P.q*a + dev P.b z) := by positivity
  have h₄ := div_mul_cancel₀ (P.M z + 4*a) hK.ne'
  rw [factor, max_eq_right ((lt_max_iff.mp hz).resolve_left (lt_irrefl _)).le, lower]
  linarith only [mul_le_mul_of_nonneg_right h₁ ha, h₂, h₃, h₄, ha, hD,
    mul_le_mul_of_nonneg_right P.q_range.2 hD]

private lemma span (z : Blocks m N) :
    ∃ l u a : ℝ, |l| ≤ a ∧ |u| ≤ a ∧ l ≤ u ∧ a ≤ K/36 ∧
      (∏ i, P.factor (z i)) ≤ 1000 * ((u-l) * (K-30*a)) ∧
      ∀ y ∈ Set.Ioc l u, P.Trace z y := by
  induction N with
  | zero =>
    refine ⟨0,1/500,1/500, by norm_num, by norm_num, by norm_num, by linarith [P.large], ?_, ?_⟩
    · simp only [Finset.univ_eq_empty, prod_empty]
      linarith [P.large]
    · exact fun y hy => by rw [Trace]; exact ⟨hy.1.le,hy.2⟩
  | succ N ih =>
    rw [Fin.prod_univ_succ]
    rcases le_or_gt (P.factor (z 0)) 0 with h | h
    · have e := le_antisymm h (le_max_left _ _)
      refine ⟨0,0,0,by simp,by simp, le_rfl,by linarith [P.pos],by simp [e],by simp⟩
    obtain ⟨l,u,a,hl,hu,hlu,ha,hp,ht⟩ := ih (Fin.tail z)
    have hg : P.Good (z 0) := h
    have hq : 0 ≤ P.q := by linarith [P.q_range.1]
    have hab (r) (hr : |r| ≤ a) : |P.F (z 0) r| ≤ P.q*a + dev P.b (z 0) :=
      (P.abs_F_le hg (hr.trans ha)).trans (by gcongr)
    have hs := (P.compare_same (z 0) hlu hu hl).1
    have hw := sub_nonneg.mpr hlu
    have hpos : 0 ≤ P.F (z 0) u - P.F (z 0) l :=
      (mul_nonneg (by linarith [P.lower_pos hg ha]) hw).trans hs
    have ha' := P.next_le hg ha
    refine ⟨_,_,_,hab l hl,hab u hu, sub_nonneg.mp hpos,ha',?_,?_⟩
    · have hp' := P.pay h ((abs_nonneg _).trans hl) ha
      have hc : 0 ≤ K-30*(P.q*a + dev P.b (z 0)) := by linarith [P.pos]
      change P.factor (z 0) * (∏ i, P.factor (Fin.tail z i)) ≤ _
      linarith only [mul_le_mul_of_nonneg_left hp h.le, mul_le_mul_of_nonneg_left hp' hw,
        mul_le_mul_of_nonneg_right hs hc]
    · intro y hy
      have hc : Continuous (P.F (z 0)) := by unfold F; fun_prop
      obtain ⟨t,⟨hl',hu'⟩,e⟩ := intermediate_value_Icc hlu hc.continuousOn
        (show y ∈ Set.Icc _ _ from ⟨hy.1.le,hy.2⟩)
      have hlt : l < t := hl'.lt_of_ne (by rintro rfl; exact hy.1.ne e)
      rw [Trace]
      exact ⟨t,ht _ ⟨hlt,hu'⟩,hg,e.symm⟩

lemma interval (z : Blocks m N) :
    ∃ l u : ℝ, -K/36 ≤ l ∧ l ≤ u ∧ u ≤ K/36 ∧
      (∏ i, P.factor (z i)) ≤ 1000 * K * (u-l) ∧
      ∀ y ∈ Set.Ioc l u, P.Trace z y := by
  obtain ⟨l,u,a,hl,hu,hlu,ha,hp,ht⟩ := P.span z
  refine ⟨l,u,by linarith [neg_le_abs l],hlu,by linarith [le_abs_self u],hp.trans ?_,ht⟩
  linarith only [mul_nonneg (sub_nonneg.mpr hlu) ((abs_nonneg _).trans hl)]

/-- Sum the interval lengths and then remove the fixed prefactor. -/
lemma factor_bound (Q : Parameters k m) (hm : 0 < m) :
    ∑ z, Q.factor z ≤ fracSF k 1 1 ^ m := by
  classical
  have hk := Q.pos
  have hf : 0 ≤ fracSF k 1 1 := zero_le_one.trans (one_le_frac k)
  apply exponential_le (C := 1000*k*(k/36- -(k:ℝ)/36)) (by positivity)
    (mul_pos (by positivity) (by linarith))
  intro N hN
  choose l u hl hlu hu hp ht using Q.interval (N := N)
  have hlen := Nat.mul_pos hN hm
  have hsum := length_sum_le (univ : Finset (Blocks m N)) (by linarith : -(k:ℝ)/36 ≤ k/36)
    (pow_nonneg hf (N*m)) (fun z _ => ⟨hl z,hlu z,hu z⟩) fun y =>
      Q.overlap hlen _ y fun z hz => ht z y (mem_filter.mp hz).2
  have prod : (∑ z, Q.factor z)^N = ∑ z : Blocks m N, ∏ i, Q.factor (z i) := by
    simpa using Fintype.prod_sum (fun (_ : Fin N) (z : Word m) => Q.factor z)
  rw [prod]
  apply le_trans (sum_le_sum fun z _ => hp z)
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [Nat.mul_comm N m, pow_mul]
  exact le_of_eq (by ring)

end Shannon.Petals.Block.Parameters
