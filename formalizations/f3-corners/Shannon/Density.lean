module

public import Shannon.Amplitude

@[expose] public section

/-!
# First-stage densities

The first stage uses a degree-ten polynomial on each third of the
circle. For estimates inside a triangle we expand the polynomial
about the value of the phase at the center of the parameter square
before taking absolute values. All evaluations and bounds use
homogeneous integer polynomials.
-/

namespace Shannon.TernaryCorner.Profile
open Finset Quad Tiles

def coeff (r : Trit) (i : ℕ) : ℤ :=
  let j := Fin.ofNat 11 i
  if r = 1 then
    ![517685613444, 0, 398002377189, 0, -419914152081, 0, 477083958883, 0,
      -336127419366, 0, 99547110720] j
  else
    (if r = 0 then 1 else (-1 : ℤ)^i) *
    ![973600273321, -180013888559, -71783560319, 15168571612, 183565157, -2046131412,
      177245898, 721521099, 167870581, -7644850, 67035092] j

def unit (m : ℕ) := 2^40 * m^10
def num (r : Trit) (x : ℤ) (m : ℕ) :=
  ∑ i ∈ range 11, coeff r i * x^i * (m:ℤ)^(10-i)

def shift (r : Trit) (c : ℤ) (m k : ℕ) := ∑ i ∈ range 11,
  coeff r i * (m:ℤ)^(10-i) * c^(i-k) * i.choose k

def norm (r : Trit) (c : ℤ) (m R : ℕ) :=
  ∑ i ∈ range 11, (shift r c m i).natAbs * R^i

noncomputable section

def f : Density := fun r x => (∑ i ∈ range 11, (coeff r i : ℝ) * x^i) / 2^40

theorem symmetry : Reflects f := by
  have e : ∀ r : Trit, ∀ i : Fin 11, coeff (-1-r) i.val = coeff r i.val * (-1)^i.val :=
    by decide +kernel
  intro r x
  unfold f
  congr 1
  apply sum_congr rfl
  intro i hi
  have q : coeff (-1-r) i = coeff r i * (-1)^i := e r ⟨i,mem_range.mp hi⟩
  rw [q,neg_eq_neg_one_mul x,mul_pow,Int.cast_mul,Int.cast_pow,Int.cast_neg,
    Int.cast_one,mul_assoc]

private theorem homogeneous (r : Trit) (x : ℝ) {m : ℕ} (h : 0 < m) :
    f r (x/m) = (∑ i ∈ range 11, (coeff r i : ℝ) * x^i * (m:ℝ)^(10-i)) / unit m := by
  have a : (0:ℝ) < m := by exact_mod_cast h
  simp only [f,unit,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [div_pow]
  field_simp
  rw [mul_assoc _ ((m:ℝ)^i),← pow_add,Nat.add_sub_of_le (show i ≤ 10 by omega)]
  ring

theorem eval (r) (x : ℤ) {m : ℕ} (h : 0 < m) :
    f r ((x:ℝ)/m) = (num r x m : ℝ) / unit m := by
  simp only [homogeneous r _ h,num,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

private theorem translated (r : Trit) (c : ℤ) (x : ℝ) {m : ℕ} (h : 0 < m) :
    f r ((c+x)/m) = (∑ i ∈ range 11, (shift r c m i : ℝ) * x^i) / unit m := by
  rw [homogeneous r _ h]
  simp only [shift,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,sum_mul]
  congr 1
  rw [sum_comm (f := fun i k => (coeff r k : ℝ) * (m:ℝ)^(10-k) * (c:ℝ)^(k-i) *
    (k.choose i : ℝ) * x^i)]
  apply sum_congr rfl
  intro i hi
  rw [add_comm _ x,add_pow,mul_sum,sum_mul]
  apply Eq.trans (b := ∑ k ∈ range (i+1), (coeff r i : ℝ) * (m:ℝ)^(10-i) *
    (c:ℝ)^(i-k) * (i.choose k : ℝ) * x^k)
  · exact sum_congr rfl fun _ _ => by ring
  · apply sum_subset (range_mono (mem_range.mp hi))
    intro j _ hj
    have e := Nat.choose_eq_zero_of_lt (not_lt.mp (mt mem_range.mpr hj))
    simp [e]

theorem major (r) (c : ℤ) {m R : ℕ} (h : 0 < m) {g : FieldFn} (a : Major g R) :
    Major (fun p => f r ((c+g p)/m)) (norm r c m R / (unit m : ℝ)) := by
  have t := (Major.sum (range 11) (fun i _ =>
    (Major.const (shift r c m i : ℝ)).mul (a.pow i))).mul (Major.const (unit m : ℝ)⁻¹)
  simp only [translated r c _ h]
  simp only [norm,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_natAbs,Int.cast_abs,div_eq_mul_inv]
  simpa only [abs_of_nonneg (by positivity : (0:ℝ) ≤ (unit m : ℝ)⁻¹)] using t

def bound (r : Trit) : ℝ := (norm r 0 2 3 / (unit 2 : ℝ))^6

theorem first : First f bound := by
  refine ⟨symmetry,fun r => ?_⟩
  have t : Major (fun p => 2*p.1) (↑(3:ℕ)) := by
    apply ((Major.const _).mul Major.x).mono
    norm_num [ρ]
  have w := (major r 0 (by decide : 0 < 2) t).pow 6
  simpa [bound] using w

def costNum := ∑ i : Node, b i.1 * ∑ r, (num r (abscissa i) scale).natAbs^6
def costDen := 2*scale*(unit scale)^6

private theorem cost_eq : axis (expense f) = costNum / (costDen:ℝ) := by
  change ∑ i : Node, mass i * (∑ r, f r (coord i) ^ 6) = _
  simp only [costNum,costDen,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_natAbs,Int.cast_abs,div_eq_mul_inv]
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mass,coord_eq]
  simp only [eval _ _ (show 0 < scale by decide),div_pow,(by decide : Even 6).pow_abs]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [mul_inv]
  ring

private theorem checkAxis : 10^9*costNum ≤ 998999999*costDen := by decide +kernel
private theorem checkBound : (∑ r, norm r 0 2 3 ^ 6) ≤ 10^8 * unit 2 ^ 6 := by decide +kernel

theorem cost : baseCost f (∑ r, bound r) ≤ 0.999 := by
  have n : (∑ r, (norm r 0 2 3:ℝ) ^ 6) ≤ (10:ℝ)^8 * (unit 2 : ℝ)^6 := by
    exact_mod_cast checkBound
  have c : (10:ℝ)^9*costNum ≤ 998999999*(costDen:ℝ) := by exact_mod_cast checkAxis
  have h : 0 < costDen := by decide +kernel
  have a : (0:ℝ) < costDen := by exact_mod_cast h
  have b : (0:ℝ) < unit 2 := by norm_num [unit]
  have q : costNum / (costDen:ℝ) ≤ 0.998999999 := (div_le_iff₀ a).mpr (by linarith)
  have l : ∑ r, bound r ≤ 10^8 := by
    simp only [bound,div_pow]
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv,div_le_iff₀ (pow_pos b _)]
    exact n
  rw [baseCost,cost_eq,tol]
  linarith

theorem cost_nn : 0 ≤ baseCost f (∑ r, bound r) := by
  rw [baseCost,cost_eq]
  exact add_nonneg (by positivity) (mul_nonneg tol_pos.le (sum_nonneg fun i _ => (first.major i).nn))

end
end Shannon.TernaryCorner.Profile
