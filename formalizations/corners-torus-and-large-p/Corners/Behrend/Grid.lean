module

public import Corners.Behrend.Cyclic
public import Corners.Behrend.Dimension
public import Corners.Ball.Grid

/-! # The grid bound with a quarter power of the logarithm -/

public section
namespace Corners.Behrend
open Real

lemma cyclic_parameter (N n : ℕ) [NeZero N] (hn : 2 ≤ n) :
    (N:ℝ)^2 * beta^n * √(n:ℝ) / (1024 * (n + 30*(N:ℝ)^(2/(n:ℝ)))) ≤ minR N := by
  let j : ZMod N →+ Torus n :=
    AddMonoidHom.mk' (fun x _ => ZMod.toAddCircle x) (by intro x y; ext; simp)
  have hi : Function.Injective j :=
    fun _ _ h => ZMod.toAddCircle_injective N (congrFun h ⟨0,by omega⟩)
  have hN : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have h := finite_embedding hi hn (one_le_rpow hN (by positivity : 0 ≤ (n:ℝ)⁻¹))
    (by rw [ZMod.card,rpow_inv_natCast_pow (by positivity) (by omega)])
  rw [ZMod.card,← Real.rpow_mul_natCast (by positivity),
    show (n:ℝ)⁻¹ * ↑(2:ℕ) = 2/n by push_cast; ring] at h
  rw [min_eq_cyclic]
  exact h

lemma rate_beta : 0 < rate beta ∧ rate beta ≤ 2 := by
  have b := beta_pos
  have u : beta < 1 := by nlinarith [beta_sq]
  have k : 1/beta ≤ 2 := (div_le_iff₀ b).mpr (by nlinarith [beta_sq])
  refine ⟨rate_pos b u,?_⟩
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) k
  rw [show logb 2 2 = 1 from div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne'] at h
  unfold rate
  rw [Real.sqrt_le_iff]
  constructor <;> linarith

lemma quarter {N : ℝ} (hN : 1 < N) {n : ℕ} (h : 2*root N/rate beta ≤ n) :
    logb 2 N ^ (1/4:ℝ) ≤ √(n:ℝ) := by
  obtain ⟨b,u⟩ := rate_beta
  have e : root N ≤ n := by
    nlinarith [(div_le_iff₀ b).mp h]
  apply le_trans _ (sqrt_le_sqrt e)
  rw [root,sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul (logb_pos (by norm_num) hN).le]
  norm_num

theorem lower :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
      c * (N:ℝ)^2 * logb 2 N ^ (1/4:ℝ) * (2:ℝ)^(-(2 * rate beta) * root N) ≤ minR N := by
  let b := rate beta
  have hb : 0 < b := rate_beta.1
  have bl := beta_pos
  let C := 2/(b * log 2 * b) + 2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨beta^2 / (1024*(C+30)),by positivity,?_⟩
  intro N hN
  have : NeZero N := ⟨by omega⟩
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨n,hd,h,h'⟩ := multiple one_pos hb hn
  rw [Nat.mul_one] at h h'
  let E := (2:ℝ)^(b * root N)
  have hp : 0 < E := by unfold E; positivity
  have a : beta^2 / E ≤ beta^n := retention beta_pos (by nlinarith [beta_sq]) h'
  have y : (n:ℝ) ≤ C * E := by simpa [C,E] using dimension hb hn hb h'
  have k : (n:ℝ) + 30 * (N:ℝ)^(2/(n:ℝ)) ≤ (C+30)*E := by
    have q : (N:ℝ)^(2/(n:ℝ)) ≤ E := price hn hb h
    linarith
  have m : (2:ℝ)^(-(2 * rate beta) * root N) = (E^2)⁻¹ := by
    rw [neg_mul,rpow_neg (by norm_num),show 2*rate beta*root N = (b*root N)*↑(2:ℕ) by
      unfold b; push_cast; ring,rpow_mul_natCast (by norm_num)]
  rw [m]
  apply le_trans _ (cyclic_parameter N n hd)
  have ht := logb_pos (by norm_num : (1:ℝ) < 2) hn
  calc
    _ = (N:ℝ)^2 * (beta^2/E) * logb 2 N ^ (1/4:ℝ) / (1024 * ((C+30)*E)) := by field_simp
    _ ≤ _ := by gcongr; exact quarter hn h

end Corners.Behrend
