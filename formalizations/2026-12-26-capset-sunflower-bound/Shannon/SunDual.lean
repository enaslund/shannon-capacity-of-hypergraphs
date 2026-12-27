module

public import Shannon.SunRows

@[expose] public section

/-! # Combining sunflower products with supporting-line inequalities -/

namespace Shannon.Flower
open Tensor Target Tangent Axial

inductive Row where
  | compare (i j : ℕ)
  | first (i : ℕ)
  | second (i : ℕ)
  | unit (i : ℕ)
  | product (f : Product)

variable (s : List ℕ) (b : Book)

def Row.price : Row → Price
  | .compare i j => Grid.support s b j (X b i) (Y b i)
  | .first i => Grid.share s i * IX b i
  | .second i => Grid.rest s i * IY b i
  | .unit i => Grid.support s b i (N 1) (N 1) * Price.inverse (ref b) 3
  | .product f => Flower.price s b f

theorem Row.valid (M : Quotes s) (r : Row) : M.Valid b (r.price s b) 1 := by
  cases r with
  | compare i j => exact ((M.x b i).support (M.y b i) j).mono (M.t i).unit.le
  | first i =>
    apply ((M.weight b i).mul (M.ix b i)).mono
    rw [← div_eq_mul_inv,div_le_one (M.t i).xp]
    exact (M.t i).px
  | second i =>
    apply ((M.other b i).mul (M.iy b i)).mono
    rw [← div_eq_mul_inv,div_le_one (M.t i).yp]
    exact (M.t i).py
  | unit i =>
    apply (((M.one b).support (M.one b) i).mul (M.gammaInv b)).mono
    rw [congrFun (section_one M.V) 1,Binary.exact_sunflower,mul_inv_cancel₀ (M.gamma b).pos.ne']
  | product f => exact M.valid b f

theorem lower_bound {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (high : (n:ℝ)/d ≤ 2)
    (l : List (ℕ × Row)) (check : (total b (Row.price s b) l n d).wins = true) :
    (n:ℝ)/d < capacity S2 := by
  by_contra! he
  obtain ⟨V⟩ := global_exists (Binary.sun 1)
  obtain ⟨t,ht⟩ := contacts V s
  have bounds : 1/1000 ≤ capacity S2 ∧ capacity S2 ≤ 128 := by
    have lo := one_le_capacity (H := S2) (by unfold S2; decide)
    constructor <;> linarith
  let M : Quotes s := ⟨⟨V,t,ht,fun _ => capacity S2,fun _ _ => bounds⟩,rfl⟩
  exact M.contradiction b _ hn hd check (Row.valid s b M) (M.gamma b) he

end Shannon.Flower
