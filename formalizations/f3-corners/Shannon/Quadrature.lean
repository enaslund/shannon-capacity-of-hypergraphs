module

public import Shannon.Mesh

@[expose] public section

/-!
# A rational quadrature rule

Each positive node is paired with its negative. Check the even moments
by integer arithmetic. For all higher orders the allowed error already
exceeds two, so the location of the nodes suffices.
-/

namespace Shannon.TernaryCorner
open Finset Mesh
noncomputable section
namespace Quad

abbrev Half := Fin 10
abbrev Node := Half × Bool
abbrev Pair := Node × Node
def scale : ℕ := 2^72
def tol : ℝ := 1 / 10^17

def a : Half → ℕ := ![
  361386278451443379184, 1075688268703239026261, 1764777107794007481268,
  2412501207216687542875, 3003678583168765003965, 3524452780163619341989,
  3962617862940318692744, 4307905288493815634226, 4552228719804475159463,
  4689917209970974319664]

def b : Half → ℕ := ![
  721357475530951161663, 704449511467790918797, 671029903991308467021,
  621882012387130557489, 558157896193539596747, 481351381419823236983,
  393263293224427557112, 295960380465783025999, 191734831245932081467,
  83179796942958610418]

def coord (i : Node) : ℝ := (if i.2 then (a i.1 : ℝ) else -(a i.1 : ℝ)) / scale
def mass (i : Node) : ℝ := (b i.1 : ℝ) / (2*scale)
def loc (e : Pair) : Point := (coord e.1,coord e.2)
def weight (e : Pair) : ℝ := (1+coord e.1)*mass e.1 * mass e.2
def plane := rule weight loc
def axis := rule mass (fun i => (coord i,0))

theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]
theorem tol_pos : 0 < tol := by norm_num [tol]
private theorem total_b : ∑ i, b i = scale := by decide +kernel
private theorem bound_a : ∀ i, a i ≤ scale := by decide +kernel

theorem coord_unit (i) : |coord i| ≤ 1 := by
  have e : (a i.1 : ℝ) ≤ scale := by exact_mod_cast bound_a i.1
  rw [coord,abs_div,abs_of_pos scale_pos,div_le_iff₀ scale_pos,one_mul]
  split <;> simpa using e

theorem mass_nn (i) : 0 ≤ mass i := by unfold mass; positivity
theorem weight_nn (i) : 0 ≤ weight i :=
  mul_nonneg (mul_nonneg (by linarith [(abs_le.mp (coord_unit i.1)).1]) (mass_nn _)) (mass_nn _)

theorem mass_sum : ∑ i, mass i = 1 := by
  have hp := scale_pos
  have e : ∑ i, (b i : ℝ) = scale := by exact_mod_cast total_b
  rw [Fintype.sum_prod_type]
  simp only [mass,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,
    div_eq_mul_inv,← mul_sum, ← sum_mul,e]
  field_simp

theorem weight_sum : ∑ i, weight i ≤ 2 := by
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, 2 * mass i * mass j := sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith [(abs_le.mp (coord_unit i)).2] : 1 + coord i ≤ 2) (mass_nn _)) (mass_nn _)
    _ = 2 := by simp only [← mul_sum,mass_sum,mul_one]

private def raw (k : ℕ) := ∑ i, b i * a i ^ k

set_option maxRecDepth 8000 in
private theorem check : ∀ j : Fin 56,
    let k := 2*j.val
    let s := scale^(k+1)
    let z := (k+1)*raw k
    10^17 * 2^k * ((z-s) + (s-z)) ≤ 3^k * s * (k+1) := by
  decide +kernel

def avg (k : ℕ) := ∑ i, mass i * coord i ^ k

private theorem pair (k) : avg k =
    (1+(-1:ℝ)^k) * (raw k : ℝ) / (2 * (scale : ℝ)^(k+1)) := by
  rw [avg, Fintype.sum_prod_type,raw,Nat.cast_sum]
  rw [div_eq_mul_inv,mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  have h := scale_pos
  rw [Fintype.sum_bool]
  simp only [mass,coord,ite_true,Bool.false_eq_true,ite_false,div_pow,
    Nat.cast_mul,Nat.cast_pow,pow_succ]
  rw [neg_eq_neg_one_mul (a i : ℝ),mul_pow]
  field_simp

private theorem low (j : Fin 56) : |avg (2*j.val) - moment (2*j.val)| ≤ tol * ρ^(2*j.val) := by
  let k := 2*j.val
  let z := (k+1)*raw k
  let s := scale^(k+1)
  have hp := scale_pos
  have h : (10:ℝ)^17 * 2^k * |(z:ℝ)-(s:ℝ)| ≤ 3^k * (s:ℝ) * (k+1) := by
    have e : (↑((z-s)+(s-z)) : ℝ) = |(z:ℝ)-(s:ℝ)| := by
      rcases le_total z s with l|l
      · rw [Nat.sub_eq_zero_of_le l,zero_add,Nat.cast_sub l,abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast l))]
      · rw [Nat.sub_eq_zero_of_le l,add_zero,Nat.cast_sub l,
          abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast l))]
    rw [← e]
    exact_mod_cast check j
  have u : (-1:ℝ)^k = 1 := by unfold k; rw [pow_mul]; norm_num
  have eq : avg k - moment k = ((z:ℝ)-(s:ℝ)) / ((s:ℝ)*(k+1)) := by
    rw [pair,moment,pow_succ (-1:ℝ),u]
    simp only [z,s,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
    field_simp
    ring
  change |avg k - moment k| ≤ tol * ρ^k
  have ps : (0:ℝ) < s := by unfold s; exact_mod_cast pow_pos (by decide : 0 < scale) _
  rw [eq,abs_div,abs_of_pos (by positivity : (0:ℝ) < s*(k+1:ℝ)),tol,ρ,div_pow]
  field_simp
  linarith

private theorem avg_bound (k) : |avg k| ≤ 1 := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← mass_sum]
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (mass_nn i),abs_pow]
  exact mul_le_of_le_one_right (mass_nn _) (pow_le_one₀ (abs_nonneg _) (coord_unit _))

theorem average (k : ℕ) : |avg k - moment k| ≤ tol * ρ^k := by
  by_cases e : k < 112
  · rcases Nat.even_or_odd k with ⟨i,h⟩|⟨i,h⟩
    · rw [show k = 2*i by omega]
      exact low ⟨i,by omega⟩
    · have u : (-1:ℝ)^k = -1 := by rw [h,pow_succ,pow_mul]; norm_num
      rw [pair,moment,pow_succ (-1:ℝ),u]
      norm_num
      exact mul_nonneg tol_pos.le (pow_nonneg rho_pos.le _)
  · have f := avg_bound k
    calc
      _ ≤ 2 := (abs_sub _ _).trans (by linarith [abs_moment k])
      _ ≤ tol * ρ^112 := by norm_num [tol,ρ]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rho_one (by omega)) tol_pos.le

private theorem plane_power (i j) :
    plane (power i j) = (avg i + avg (i+1)) * avg j := by
  change ∑ z : Pair, weight z * power i j (loc z) = _
  rw [Fintype.sum_prod_type,avg,avg,avg,← sum_add_distrib,sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  exact sum_congr rfl fun v _ => by simp only [weight,power,loc,pow_succ]; ring

theorem plane_tested {N} (hn : 0 < N) :
    Tested (array N - plane) (8/N + 5*tol) := by
  intro i j
  have t := tol_pos
  have r := rho_pos
  have hi : |(avg i + avg (i+1)) - (moment i + moment (i+1))| ≤ 3*tol*ρ^i := by
    rw [add_sub_add_comm]
    apply (abs_add_le _ _).trans ((add_le_add (average i) (average (i+1))).trans _)
    rw [pow_succ]
    nlinarith [show 0 ≤ tol * ρ^i by positivity,show ρ = 3/2 by rfl]
  have bound : |plane (power i j) - (moment i + moment (i+1)) * moment j| ≤
      5*tol*ρ^(i+j) := by
    rw [plane_power,show (avg i + avg (i+1)) * avg j - (moment i + moment (i+1)) * moment j =
      (avg i + avg (i+1) - (moment i + moment (i+1)))*avg j +
      (moment i + moment (i+1)) * (avg j - moment j) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have hm : |moment i + moment (i+1)| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [abs_moment i,abs_moment (i+1)])
    apply (add_le_add (mul_le_mul hi (avg_bound _) (abs_nonneg _) (by positivity))
      (mul_le_mul hm (average j) (abs_nonneg _) (by norm_num))).trans
    have a := pow_le_pow_right₀ rho_one (show i ≤ i+j by omega)
    have b := pow_le_pow_right₀ rho_one (show j ≤ i+j by omega)
    linarith [mul_le_mul_of_nonneg_left a t.le,mul_le_mul_of_nonneg_left b t.le]
  rw [LinearMap.sub_apply,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (area hn i j) (by rwa [abs_sub_comm]))

def rowRule (N : ℕ) := rule (fun _ : Fin N => (N:ℝ)⁻¹) (fun i => (endpt i,0))

theorem row_tested {N} (hn : 0 < N) :
    Tested (rowRule N - axis) (4/N + tol) := by
  intro i j
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have t := tol_pos
  have r := rho_pos
  rw [LinearMap.sub_apply]
  cases j with
  | succ j =>
    simp only [rowRule,rule,axis,LinearMap.coe_mk,AddHom.coe_mk,power,zero_pow
      (Nat.succ_ne_zero _), mul_zero,sum_const_zero,sub_zero,abs_zero]
    positivity
  | zero =>
    change |(∑ a : Fin N, (N:ℝ)⁻¹ * power i 0 (endpt a,0)) -
      ∑ a, mass a * power i 0 (coord a,0)| ≤ _
    simp only [power,pow_zero,mul_one,Nat.add_zero, ← mul_sum]
    rw [add_mul]
    apply (abs_sub_le _ (moment i) _).trans
    apply add_le_add _ (by rw [abs_sub_comm]; exact average i)
    rw [show (N:ℝ)⁻¹ * (∑ a : Fin N, endpt a ^ i) - moment i =
      ((∑ a : Fin N, endpt a ^ i) - N * moment i)/N by field_simp,abs_div,abs_of_pos hp,
      div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right ((row hn i).trans _) hp.le
    linarith [exponent i]

end Quad
end
end Shannon.TernaryCorner
