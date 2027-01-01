module

public import Capflower.Cycle
public import Capflower.Quartic
public import Capflower.Sixth
public import Capflower.Weighted

@[expose] public section

/-!
# The weighted product of a capset and sunflower coordinate

Write P(x,y) for the capacity of the product. A single valuation
attaining P(x,y) gives both lower bounds. For the upper bounds take
a valuation attaining the capset or capflower capacity.
-/

noncomputable section
namespace Shannon
open Tensor Target Capflower
local notation "Θ" => capacity

namespace Capflower

private def jointModel : Model (Fin 3 × Fin 2) :=
  ⟨fun i j k => C3 i.1 j.1 k.1 ∧ S2 i.2 j.2 k.2,
    fun i => ⟨C3_diag _,ordered.diag i.2⟩⟩

private def wt (x y : ℝ) (a : Fin 3 × Fin 2) : ℝ := if a.2 = 0 then x else y

private lemma joint_price {T : Graph} (V : Global T) {x y : ℝ} (hy : 0 < y) :
    jointModel.price V (wt x y) = V.val cap * S V x y := by
  have he : ∃ a, 0 < wt x y a := ⟨(0,1),hy⟩
  let G := Signed.product cap (Binary.weighted x y hy)
  rw [jointModel.eq V he, ordered_value V _ _ hy, ← Binary.value V (g := Binary.weighted x y hy)
    hy rfl, ← V.multiply _ _ G rfl]
  congr 1
  have hw : (fun a => (wt x y a).toNNReal) = fun a =>
      cap.val.mass a.1 * (Binary.weighted x y hy).val.mass a.2 := by
    funext a
    erw [cap_mass,one_mul]
    simp only [wt,Binary.weighted,Weighted.sun]
    split <;> rfl
  apply Subtype.ext
  simp only [G,Model.graph,jointModel,hw,Signed.product,Weighted.prod]
  rfl

lemma joint_bound {T : Graph} (V : Global T) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    capsetSunflower x y ≤ V.val cap * S V x y := by
  rw [← joint_price V hy]
  exact weighted_le V jointModel (u := wt x y) ⟨(0,1),hy⟩ (by intro i; unfold wt; split <;> linarith)

private lemma joint_exact {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    ∃ T : Graph, ∃ V : Global T, capsetSunflower x y = V.val cap * S V x y := by
  have h : ∃ a, 0 < wt x y a := ⟨(0,1),hy⟩
  obtain ⟨V⟩ := global_exists (jointModel.graph _ h)
  exact ⟨_,V,(weighted_eq jointModel h (by intro i; unfold wt; split <;> linarith) V).trans
    (joint_price V hy)⟩

end Capflower

/-- The weighted product dominates the product of the separate capacities. -/
theorem capset_sunflower_weighted {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Θ C3 * weightedCapacity S2 ![x,y] ≤ capsetSunflower x y := by
  obtain ⟨_,V,h⟩ := joint_exact hx hy
  rw [h]
  have hp := zero_le_one.trans (one_le_capacity C3_diag)
  refine le_trans (mul_le_mul_of_nonneg_left (weighted_le V ordered ⟨1,hy⟩ ?_) hp)
    (mul_le_mul_of_nonneg_right (cap_le V) (ordered.nonneg V _))
  intro i; fin_cases i <;> simp [hx,hy.le]

/-- The cyclic product gives a common lower bound for every binary weighting. -/
theorem capflower_weighted_cycle {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (x+y) * Θ (fun i j k : Fin 3 × Fin 3 => C3 i.1 j.1 k.1 ∧ Cyclic3 i.2 j.2 k.2) ≤
      3 * capsetSunflower x y := by
  obtain ⟨_,V,h⟩ := joint_exact hx hy
  rw [h]
  have hu := V.dominate cycleProduct cycle_mass
  rw [V.multiply cap cycle cycleProduct rfl] at hu
  change (x+y) * Θ cycleProduct.val.H ≤ _
  linarith only [mul_le_mul_of_nonneg_left hu (add_nonneg hx hy.le),
    mul_le_mul_of_nonneg_left (cycle_weight V hx hy) (V.pos cap).le]

/-- For arbitrary binary weights the product supplies the upper bound. -/
theorem capflower_weighted_shear {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (x+y) * Θ CF ≤ capsetSunflower x y := by
  linarith only [capflower_weighted_cycle hx hy,
    mul_le_mul_of_nonneg_left capflower_cycle_product.1 (add_nonneg hx hy.le)]

/-- At weights 2 and 1 the product is bounded by the capset square. -/
theorem capflower_weighted_parabola :
    Θ (fun i j k : Fin 3 × Fin 3 => C3 i.1 j.1 k.1 ∧ Cyclic3 i.2 j.2 k.2) ≤
      capsetSunflower 2 1 ∧ capsetSunflower 2 1 ≤ Θ C3 ^ 2 := by
  obtain ⟨V⟩ := global_exists cap
  constructor
  · linarith only [capflower_weighted_cycle (by norm_num : (0:ℝ) ≤ 2) zero_lt_one]
  · refine (joint_bound V (by norm_num) zero_lt_one).trans ?_
    rw [exact_cap V,sq]
    exact mul_le_mul_of_nonneg_left (Target.two V) (zero_le_one.trans (one_le_capacity C3_diag))

/-- The quartic controls the joint product even if its capacity
exceeds the product of the two capacities. -/
theorem capflower_weighted_joint :
    capsetSunflower (Θ C3) 1 ≤ Θ CF ^ 4 := by
  obtain ⟨V⟩ := global_exists cf
  have hg := V.pos cap
  have h := quartic V hg le_rfl
  rw [S_scale V _ _ (sq_nonneg _) hg,sq,mul_div_cancel_right₀ _ hg.ne',exact_cf V] at h
  refine (joint_bound V (zero_le_one.trans (one_le_capacity C3_diag)) zero_lt_one).trans
    ((mul_le_mul_of_nonneg_left ?_ hg.le).trans h)
  refine ordered.mono V ?_ ?_
  · intro i; fin_cases i <;> simp [hg.le]
  intro i; fin_cases i
  · exact cap_le V
  exact le_rfl

/-- The stronger form of the cubic uses the full weighted binary capacity. -/
theorem capflower_weighted_cubic :
    weightedCapacity S2 ![2 * Θ CF, Θ C3] ≤ Θ CF ^ 3 := by
  obtain ⟨V⟩ := global_exists cf
  have hg := zero_lt_one.trans_le (one_le_capacity C3_diag)
  have hc := V.pos cf
  rw [← exact_cf V]
  exact (weighted_le V ordered ⟨1,hg⟩
    (by intro i; fin_cases i <;> simp <;> positivity)).trans (cube_at V (cap_le V))

/-- The twelve words give the binary capacity at weights Γ and 1. -/
theorem capflower_weighted_quartic :
    Θ C3 * weightedCapacity S2 ![Θ C3, 1] ≤ Θ CF ^ 4 := by
  exact (capset_sunflower_weighted (zero_le_one.trans (one_le_capacity C3_diag)) zero_lt_one).trans
    capflower_weighted_joint

/-- The signed comparison before averaging the two arms. -/
theorem capflower_weighted_sixth :
    weightedCapacity (Ak 2) ![Θ C3 ^ 2, 4 * Θ CF * Θ C3, 4 * Θ CF ^ 2] ≤ Θ CF ^ 6 := by
  obtain ⟨V⟩ := global_exists cf
  have hg := zero_lt_one.trans_le (one_le_capacity C3_diag)
  have hc := V.pos cf
  rw [← exact_cf V, show (6 : ℕ) = 3 * 2 from rfl, pow_mul]
  have h := (binary_square V (by positivity : 0 < 2 * V.val cf) hg).trans
    (pow_le_pow_left₀ (ordered.nonneg V _) (cube_at V (cap_le V)) 2)
  rw [← mul_assoc 2 2, show (2:ℝ)*2 = 4 by norm_num,mul_pow,show (2:ℝ)^2 = 4 by norm_num] at h
  refine (weighted_le V Target.signed ⟨0,pow_pos hg 2⟩ ?_).trans h
  intro i; fin_cases i <;> simp <;> positivity

end Shannon
