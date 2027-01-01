module

public import CompleteGraph.Threshold
public import CompleteGraph.Blocks
public import CompleteGraph.Cube
public import CompleteGraph.Limit
public import CompleteGraph.Inversion
public import CompleteGraph.Cuts
public import CompleteGraph.WeightedCube
public import CompleteGraph.Records
public import CompleteGraph.Five

@[expose] public section

/-!
# Rates and finite codes

Here the cubic estimate is expressed with an actual cube root. A strict
lower bound yields codes in every sufficiently large dimension, whereas
an upper bound bounds the size of every code of positive length.
-/

noncomputable section
namespace Shannon.Complete
open Filter Real

/-- The unit specialization of the tilted estimate used at four letters. -/
theorem tilted_unit : 1.5862768885 < F 1 := by
  have h := Tilt.verified 1 le_rfl (by norm_num)
  have u := LogBounds.upper 15862768885 10000000000 461389690984000 (by decide +kernel)
  apply LogBounds.lower_F (by norm_num)
  norm_num at u h ⊢
  linarith only [h,u]

/-- The finite-alphabet upper estimate in root form. -/
theorem cube_upper {n : ℕ} (hn : 4 ≤ n) :
    k n < (42.10676814*(n:ℝ) - 103.96861125) ^ ((1:ℝ)/3) := by
  have : NeZero n := ⟨by omega⟩
  have h := Real.rpow_lt_rpow (pow_nonneg (k_pos n).le 3) (cube_root hn)
    (by norm_num : 0 < (3:ℝ)⁻¹)
  have e := Real.pow_rpow_inv_natCast (k_pos n).le (by decide : 3 ≠ (0:ℕ))
  simp only [Nat.cast_ofNat] at e
  rw [e] at h
  rwa [one_div]

theorem two_sided {n : ℕ} (hn : 4 ≤ n) :
    √10 * exp (-9.6065 * ((n:ℝ)+5)^(-(log 3/log 2))) < k n ∧
    k n < (42.10676814*(n:ℝ) - 103.96861125) ^ ((1:ℝ)/3) :=
  ⟨lower_shifted hn,cube_upper hn⟩

/-- A finite version, with no asymptotic error factor. -/
theorem finite_upper {n d : ℕ} (hn : 4 ≤ n) (hd : 0 < d) {ι : Type} [Fintype ι]
    {w : ι → Fin d → Fin n} (h : IsCode (K n) w) :
    (Fintype.card ι : ℝ)^3 < (42.10676814*(n:ℝ) - 103.96861125)^d ∧
    (Fintype.card ι : ℝ) ≤ (1+2*√((n:ℝ)-2))^d := by
  have : NeZero n := ⟨by omega⟩
  have hc : (Fintype.card ι : ℝ) ≤ k n^d := h.card_le_capacity_pow diag hd
  constructor
  · refine lt_of_le_of_lt (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 3) ?_
    rw [← pow_mul,mul_comm d,pow_mul]
    exact pow_lt_pow_left₀ (cube_root hn) (pow_nonneg (k_pos _).le _) hd.ne'
  · exact hc.trans (pow_le_pow_left₀ (k_pos _).le (square_root (by omega)) d)

/-- Existence of large codes at all sufficiently large lengths. -/
def LargeCodes (n : ℕ) (b : ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin d → Fin n),
    IsCode (K n) w ∧ b^d < (@Fintype.card ι f : ℝ)

theorem large_codes {n : ℕ} [NeZero n] {b : ℝ} (hb : 1 ≤ b) (h : b < k n) :
    LargeCodes n b := eventually_large_codes hb h

theorem four_codes : LargeCodes 4 2.441271042 := large_codes (by norm_num) four
theorem five_codes : LargeCodes 5 2.547825615 := large_codes (by norm_num) five

theorem more_than_ternary {n : ℕ} (hn : 20 ≤ n) : LargeCodes n 3 := by
  have : NeZero n := ⟨by omega⟩
  exact large_codes (by norm_num) (above_three hn)

end Shannon.Complete
