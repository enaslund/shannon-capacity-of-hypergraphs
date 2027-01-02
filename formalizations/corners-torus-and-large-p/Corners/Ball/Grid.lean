module

public import Corners.Lattice.Lower
public import Corners.Lattice.Embedding

/-! # A narrow height interval removes all nonzero grid steps -/

public section
noncomputable section
namespace Corners
open MeasureTheory Set Ball Real

variable {d p : ℕ} {R : ℝ} {S : Block d}

lemma Ball.parallelogram (x y : Vec d) :
    rad (x+y)^2 + rad (x-y)^2 = 2*rad x^2 + 2*rad y^2 := by
  simp only [rad_sq,Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply,Pi.sub_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma Ball.spread {x y : Vec d} (h : (x,y) ∈ triangles d R (width d)) :
    rad (x-y)^2 - (3-16*width d)*R^2 ∈ Icc (0:ℝ) (20*width d*R^2) := by
  have t (z : Vec d) (hz : z ∈ rim d R (width d)) :
      (1-4*width d)*R^2 ≤ rad z^2 ∧ rad z^2 ≤ R^2 :=
    ⟨(mul_le_mul_of_nonneg_right
        (show 1-4*width d ≤ exp (-4*width d) by linarith [add_one_le_exp (-4*width d)])
        (sq_nonneg R)).trans hz.1,pow_le_pow_left₀ (rad_nn z) hz.2 2⟩
  constructor <;> linarith [parallelogram x y,t x h.1,t y h.2.1,t (x+y) h.2.2]

variable {G : Type*} [AddCommGroup G] [Fintype G] {P : ℝ}

theorem Geometric.count {j : G →+ Torus d} (hj : Function.Injective j) (hs : Geometric R P j S)
    (hS : MeasurableSet S) (hR : 0 < R) (hd : 0 < d) (hp : 0 < P) :
    (Fintype.card G:ℝ)^2 * volume.real S ≤ (1+30*P^2/d) * groupR G := by
  obtain ⟨φ,u,hu,hu',hz,h⟩ := hs
  let F := fun z : Torus d × Torus d => rad (u z.1-u z.2)^2 - (3-16*width d)*R^2
  have H : Measurable F := ((rad_continuous.measurable.comp
    ((hu.comp measurable_fst).sub (hu.comp measurable_snd))).pow_const 2).sub measurable_const
  have ha := width_pos hd
  obtain ⟨K,hk,hm,hv,hsl⟩ := slab hS H (by positivity : 0 ≤ 20*width d*R^2)
    (by positivity : 0 < R^2 / P^2) (fun z h' => spread (h _ _ h').1)
  have t : (Fintype.card G:ℝ)^2 * volume.real K ≤ groupR G := by
    apply group_count j hm
    intro x y t h₀ h₁ h₂
    let g := j t
    let w := u (x+g) - u x
    have e : w = u (y+g) - u y := by
      have he := (h (x+g) y (hk h₁)).2
      rw [add_right_comm,add_assoc,← (h x (y+g) (hk h₂)).2] at he
      unfold w
      exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
    have E : F (x+g,y) + F (x,y+g) = 2*F (x,y) + 2*rad w^2 := by
      have h' := parallelogram (u x - u y) w
      rw [show u x - u y + w = u (x+g)-u y by unfold w; abel,
          show u x - u y - w = u x-u (y+g) by rw [e]; abel] at h'
      simp only [F]
      linarith
    have h₁' := hsl (x+g,y) h₁ (x,y) h₀
    have h₂' := hsl (x,y+g) h₂ (x,y) h₀
    have hw : rad w^2 < R^2 / P^2 := by linarith
    have hw' : φ w = g := by rw [show w = u (x+g)-u x from rfl,map_sub,hu',hu',add_sub_cancel_left]
    have hzero : w = 0 := hz t w (show rad w ≤ R/P by
      apply le_of_sq_le_sq _ (by positivity)
      rw [div_pow]; exact hw.le) hw'
    apply hj
    rw [map_zero]
    exact hw'.symm.trans (by rw [hzero,map_zero])
  rw [show 1 + 20 * width d * R^2 / (R^2/P^2) = 1 + 30*P^2/d by
    unfold width; field_simp; ring] at hv
  apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (Fintype.card G:ℝ)^2)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left t (by positivity)

lemma finite_embedding {j : G →+ Torus d} (hj : Function.Injective j) (hd : 2 ≤ d)
    (hp : 1 ≤ P) (he : P^d = Fintype.card G) :
    (Fintype.card G:ℝ)^2 * beta^d * √(d:ℝ) / (1024 * (d + 30*P^2)) ≤ groupR G := by
  have hd' : 0 < d := by omega
  have hP : 0 < P := by linarith
  obtain ⟨S,R,hR,hS,_,h,g⟩ := geometric hd j
    (fun i => by rw [← map_nsmul,card_nsmul_eq_zero,map_zero]) hp he
  have u := (mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right (ratio_bounds hd).1 (by norm_num : (0:ℝ) ≤ 256)).trans h)
    (sq_nonneg (Fintype.card G:ℝ))).trans (g.count hj hS hR hd' hP)
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ d by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 1+30*P^2/d by positivity)
  apply le_trans _ u
  apply le_of_eq
  field_simp
  rw [hs]
  ring

theorem finite_abelian (hd : 2 ≤ d) {s : Fin d → G} (hs : AddSubgroup.closure (range s) = ⊤) :
    (Fintype.card G:ℝ)^2 * beta^d * √(d:ℝ) /
      (1024 * (d + 30*(Fintype.card G:ℝ)^(2/(d:ℝ)))) ≤ groupR G := by
  obtain ⟨j,hj⟩ := embed hs
  have a : (1:ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have k := finite_embedding hj hd (one_le_rpow a (by positivity : 0 ≤ (d:ℝ)⁻¹))
    (rpow_inv_natCast_pow (by positivity) (by omega))
  rw [← Real.rpow_mul_natCast (by positivity),show (d:ℝ)⁻¹ * ↑(2:ℕ) = 2/d by push_cast; ring] at k
  exact k

theorem finite_lower (p d : ℕ) [NeZero p] (hd : 2 ≤ d) :
    (p:ℝ)^(2*d) * beta^d * √(d:ℝ) / (1024 * (d + 30*(p:ℝ)^2)) ≤ r p d := by
  have hj : Function.Injective (gridHom p d) :=
    fun _ _ h => funext fun i => ZMod.toAddCircle_injective p (congrFun h i)
  have k := finite_embedding hj hd (show (1:ℝ) ≤ p by exact_mod_cast NeZero.pos p)
    (by rw [card_space,Nat.cast_pow])
  rw [card_space,Nat.cast_pow,← pow_mul,Nat.mul_comm d] at k
  exact k

end Corners
