module

public import Corners.Ball.Grid
import Mathlib.Combinatorics.Additive.Corner.Roth

/-! # Reversing the order of the dimension and modulus limits -/

public section
namespace Corners
open Filter Topology Real

lemma fixed_root {n : ℕ} (hn : 0 < n) :
    Tendsto (fun p : ℕ => (r p n : ℝ) ^ (n⁻¹ : ℝ) / (p:ℝ)^2) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ ha => Eventually.of_forall fun _ =>
    ha.trans_le (by positivity),?_⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop (cornersTheoremBound (ε^n)),
    eventually_gt_atTop 0] with p hp hp'
  have : NeZero p := ⟨hp'.ne'⟩
  have hcard : cornersTheoremBound (ε^n) ≤ Fintype.card (Space p n) :=
    (hp.trans (Nat.le_self_pow hn.ne' p)).trans_eq (card_space p n).symm
  obtain ⟨s,hs,he⟩ := r_spec p n
  have h := lt_of_not_ge fun t => corners_theorem _ (pow_pos hε n) hcard s t hs
  rw [card_space,Nat.cast_pow,← he,← pow_mul,mul_comm n, pow_mul,← mul_pow] at h
  rw [div_lt_iff₀ (by positivity)]
  exact lt_of_not_ge fun t => h.not_ge <| (pow_le_pow_left₀ (by positivity) t n).trans_eq
    (rpow_inv_natCast_pow (by positivity) hn.ne')

/-- Embed two coordinates in four to obtain an order p³ lower bound. -/
lemma two_coordinates (p : ℕ) [NeZero p] :
    (p:ℝ)/40000 ≤ (r p 2:ℝ) / (p:ℝ)^2 := by
  let j : Space p 2 →+ Torus 4 := AddMonoidHom.mk'
    (fun x => Fin.append (gridHom p 2 x) (0 : Torus 2)) (by
      intro x y
      rw [map_add]
      ext i
      fin_cases i <;> simp [Fin.append,Fin.addCases])
  have hj : Function.Injective j := by
    intro x y h
    funext i
    apply ZMod.toAddCircle_injective p
    simpa [j,gridHom] using congrFun h (Fin.castAdd 2 i)
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast NeZero.pos p
  have k := finite_embedding hj (by decide) (Real.one_le_sqrt.mpr hp) (by
    rw [card_space,Nat.cast_pow,show 4 = 2*2 from rfl,pow_mul,sq_sqrt (by positivity)])
  rw [card_space,Nat.cast_pow,Nat.cast_ofNat,
    sq_sqrt (by positivity),show beta^4 = (beta^2)^2 by ring, beta_sq,
    show √(4:ℝ) = 2 by rw [sqrt_eq_iff_mul_self_eq] <;> norm_num] at k
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ k
  field_simp
  nlinarith

lemma fixed_unrooted {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun p : ℕ => (r p n : ℝ) / (p:ℝ)^2) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0:ℝ) < 40000))
  filter_upwards [eventually_gt_atTop 0] with p hp
  have : NeZero p := ⟨hp.ne'⟩
  have h := (Nat.le_mul_of_pos_right _ (one_le_r p (n-2))).trans (r_mul p 2 (n-2))
  rw [Nat.add_sub_of_le hn] at h
  exact (two_coordinates p).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))

end Corners
