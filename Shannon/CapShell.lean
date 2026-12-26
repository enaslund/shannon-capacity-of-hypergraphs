module

public import Shannon.CapLedger
public import Shannon.Nested

@[expose] public section

/-!
# Pricing a mixed product of three ternary weights

The contribution of the last kind has a variable denominator E.
The mixture combines it with the two fixed fractions before multiplication
by the active price and a single application of the ordered gate.
-/
namespace Shannon.CapShell
open Tensor (Global)
open Ledger Target Target.Nested

variable {V : Global cap} {h x : ℝ → ℝ} {φ : ℕ → ℝ}

def Layers (V : Global cap) (η : ℝ) : Prop :=
  ∀ {m : ℕ} (ρ : Fin m → ℝ), (∀ i, 0 ≤ ρ i) →
    capacity C3 / 3 * S V (η * ∑ i, ρ i) 1 ≤ ∏ i, K V (1/2) (1/2) (ρ i)

def mass (j k n w : ℕ) : Expr :=
  let e := constQ (lg (3*j+2*k) 48)
  let a := add (constQ (lg (6*n) 1)) (scale (-1) (unit 4))
  if n = 0 then e else if 3*j+2*k = 0 then a else mixture (min w (10^12)) e a

theorem mass_ok (G : Good V h x φ) (e : φ 4 = rightBound (E V)) (j k n w : ℕ)
    (nonzero : 0 < j+k+n) :
    Est φ (mass j k n w) ((j:ℝ)/16 + (k:ℝ)/24 + 6*(n:ℝ)/ E V) := by
  have cst (hle : 0 < 3*j+2*k) :
      Est φ (constQ (lg (3*j+2*k) 48)) ((j:ℝ)/16 + (k:ℝ)/24) := by
    rw [show (j:ℝ)/16 + (k:ℝ)/24 = ((3*j+2*k:ℕ):ℝ)/48 by push_cast; ring]
    refine ⟨by positivity,?_⟩
    rw [value_constQ G.zero]
    simpa only [Nat.cast_ofNat] using lg_le (3*j+2*k) 48 hle (by decide)
  simp only [mass]
  split
  next hn =>
    subst n
    simpa only [Nat.cast_zero,mul_zero,zero_div,add_zero] using cst (by omega)
  next hn =>
    have h₁ : 0 < E V := by linarith [(E_bounds V).1]
    have h₂ : 0 < 6*n := by omega
    have extra : Est φ (add (constQ (lg (6*n) 1)) (scale (-1) (unit 4)))
        (6*(n:ℝ)/ E V) := by
      rw [show 6*(n:ℝ) = ((6*n:ℕ):ℝ) by push_cast; rfl]
      refine ⟨by positivity,?_⟩
      rw [value_add,value_scale,value_unit,e,Rat.cast_neg,Rat.cast_one,neg_one_mul,
        rightBound,rightBound,Real.log_div (by positivity) h₁.ne',sub_div,sub_eq_add_neg]
      exact add_le_add (Est.num G.zero _ h₂).2 le_rfl
    split
    next hjk =>
      have hj : j = 0 := by omega
      have hk : k = 0 := by omega
      rw [hj,hk,Nat.cast_zero,zero_div,zero_div,zero_add,zero_add]
      exact extra
    next hjk => exact Est.mix G.zero w (cst (by omega)) extra

def shell (i j k n w : ℕ) : Expr :=
  if 0 < j+k+n then
    let z := gate i (add (unit 6) (mass j k n w)) []
    let a := add (add (scale n (unit 4)) (add (unit 1) (constQ (lg 1 3)))) z
    add a (scale (-1) (add (add (scale j (unit 2)) (scale k (unit 3))) (scale n (unit 5))))
  else []

theorem shell_ok (M : MinProfile (Binary.s V) h x) {η : ℝ} (hp : 0 < η)
    (L : Layers V η) (i j k n w : ℕ) :
    value (prices h x (rightBound (capacity C3)) (rightBound (y V)) (rightBound (r V))
      (rightBound (E V)) (rightBound (f V)) (rightBound η)) (shell i j k n w) ≤ 0 := by
  let φ := prices h x (rightBound (capacity C3)) (rightBound (y V)) (rightBound (r V))
    (rightBound (E V)) (rightBound (f V)) (rightBound η)
  have G : Good V h x φ := good_prices M _ _ _ _ _ _
  unfold shell
  split
  next hs =>
    have hE : 0 < E V := by linarith [(E_bounds V).1]
    have hY : 0 < y V := by linarith [(y_bounds V).1]
    have hR : 0 < r V := by linarith [(r_bounds V).1]
    have hF : 0 < f V := by linarith [(f_bounds V).1]
    have X : Est φ (scale n (unit 4)) (E V ^ n) := by
      refine ⟨pow_pos hE _,?_⟩
      rw [value_scale,value_unit,Rat.cast_natCast]
      change (n:ℝ) * rightBound (E V) ≤ _
      rw [rightBound,rightBound,Real.log_pow,mul_div_assoc]
    have T : Est φ (unit 1) (capacity C3) :=
      ⟨zero_lt_one.trans_le (one_le_capacity C3_diag),by rw [value_unit]; exact le_rfl⟩
    have t : Est φ (constQ (lg 1 3)) (1/3) := by
      refine ⟨by norm_num,?_⟩
      rw [value_constQ G.zero]
      simpa only [Nat.cast_one,Nat.cast_ofNat] using lg_le 1 3 (by decide) (by decide)
    have ep : Est φ (unit 6) η := ⟨hp,by rw [value_unit]; exact le_rfl⟩
    have g := Rank.gate_est G i (ep.mul (mass_ok G rfl j k n w hs)) (Est.one _)
    have A := (X.mul (T.mul t)).mul g
    rw [show capacity C3 * (1/3) = capacity C3 / 3 by ring] at A
    have le := A.2.trans (div_le_div_of_nonneg_right (Real.log_le_log A.1 (mixed V L j k n))
      (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
    have eq : value φ (add (add (scale j (unit 2)) (scale k (unit 3))) (scale n (unit 5))) =
        rightBound (y V ^ j * r V ^ k * f V ^ n) := by
      simp only [value_add,value_scale,value_unit,Rat.cast_natCast,φ,prices,rightBound,
        Real.log_mul (mul_pos (pow_pos hY j) (pow_pos hR k)).ne' (pow_pos hF n).ne',
        Real.log_mul (pow_pos hY j).ne' (pow_pos hR k).ne',Real.log_pow]
      ring
    unfold rightBound at eq
    rw [← eq] at le
    change value φ (add _ (scale (-1) _)) ≤ 0
    rw [value_add,value_scale,Rat.cast_neg,Rat.cast_one,neg_one_mul,← sub_eq_add_neg]
    exact sub_nonpos.mpr le
  · simp [value]
end Shannon.CapShell
