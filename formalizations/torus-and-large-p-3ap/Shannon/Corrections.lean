module

public import Shannon.Small

@[expose] public section

namespace Shannon

variable {m : ℕ}

lemma Signed.finite (m : ℕ) (hm : Odd m) (h : 3 ≤ m)
    (hs : m ≤ 55 ∨ m = 59 ∨ m = 63 ∨ m = 67) :
    (Signed.Chart.price m : ℝ) / 10000000000 ≤ capacity (P m) := by
  have cases : m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 13 ∨
      m = 15 ∨ m = 17 ∨ m = 19 ∨ m = 21 ∨ m = 23 ∨ m = 25 ∨ m = 27 ∨
      m = 29 ∨ m = 31 ∨ m = 33 ∨ m = 35 ∨ m = 37 ∨ m = 39 ∨ m = 41 ∨
      m = 43 ∨ m = 45 ∨ m = 47 ∨ m = 49 ∨ m = 51 ∨ m = 53 ∨ m = 55 ∨
      m = 59 ∨ m = 63 ∨ m = 67 := by
    obtain ⟨k,hk⟩ := hm
    omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound3
  · exact bound5
  · exact bound7
  · exact bound9
  · exact bound11
  · exact bound13
  · exact bound15
  · exact bound17
  · exact bound19
  · exact bound21
  · exact bound23
  · exact bound25
  · exact bound27
  · exact bound29
  · exact bound31
  · exact bound33
  · exact bound35
  · exact bound37
  · exact bound39
  · exact bound41
  · exact bound43
  · exact bound45
  · exact bound47
  · exact bound49
  · exact bound51
  · exact bound53
  · exact bound55
  · exact bound59
  · exact bound63
  · exact bound67

/-- The paired estimate exceeds the main coefficient in precisely these cases. -/
theorem finite_corrections (hm : Odd m) (h : 3 ≤ m)
    (big : 56 ≤ m → 0.584400 * (m : ℝ) < capacity (P m)) :
    0.584400 * (m : ℝ) < capacity (P m) ∧
    0.5805185349 * (m : ℝ) + (if m % 4 = 1 then 0.216 else 0.272) ≤ capacity (P m) := by
  by_cases hs : m ≤ 55 ∨ m = 59 ∨ m = 63 ∨ m = 67
  · have ht := Signed.finite m hm h hs
    rw [Signed.Chart.price] at ht
    by_cases hq : m % 4 = 1
    · simp only [hq,ite_true] at ht ⊢
      push_cast at ht
      have h₁ : (m:ℝ) ≤ 55 := by exact_mod_cast (show m ≤ 55 by omega)
      constructor <;> linarith
    · simp only [hq,ite_false] at ht ⊢
      push_cast at ht
      have h₁ : (m:ℝ) ≤ 67 := by exact_mod_cast (show m ≤ 67 by omega)
      constructor <;> linarith
  · have ht := big (by omega)
    refine ⟨ht,?_⟩
    obtain ⟨k,hk⟩ := hm
    split
    · have h₁ : (56:ℝ) ≤ m := by exact_mod_cast (show 56 ≤ m by omega)
      linarith
    · have h₁ : (71:ℝ) ≤ m := by exact_mod_cast (show 71 ≤ m by omega)
      linarith

/-- Consequences with constant and truncated additive corrections. -/
theorem additions (hu : 0.584400 * (m : ℝ) < capacity (P m))
    (ha : 0.5805185349 * (m : ℝ) + (if m % 4 = 1 then 0.216 else 0.272) ≤ capacity (P m)) :
    0.584265 * (m : ℝ) + 0.020 * min 1 (0.0014*(m:ℝ)) < capacity (P m) ∧
    0.581283 * (m : ℝ) + 0.0365 ≤ capacity (P m) ∧
    0.58128 * (m : ℝ) + (if m % 4 = 1 then 0.065 else 0.068) ≤ capacity (P m) ∧
    0.583031 * (m : ℝ) + 0.041 ≤ capacity (P m) ∧
    0.583104 * (m : ℝ) + 0.047 ≤ capacity (P m) ∧
    0.583336 * (m : ℝ) + 0.040 ≤ capacity (P m) ∧
    0.583441 * (m : ℝ) + 0.030 ≤ capacity (P m) ∧
    0.583610 * (m : ℝ) + 0.013 ≤ capacity (P m) ∧
    0.583875 * (m : ℝ) + 0.0044 ≤ capacity (P m) := by
  have h₁ := Nat.cast_nonneg (α := ℝ) m
  have h₂ := min_le_right (1:ℝ) (0.0014*m)
  by_cases hq : m % 4 = 1 <;> simp only [hq,ite_true,ite_false] at ha ⊢ <;> repeat' apply And.intro
  all_goals linarith only [hu,ha,h₁,h₂]

theorem weighted (hm : 3 ≤ m) (hu : 0.584400 * (m : ℝ) < capacity (P m)) :
    0.304836484 * (m : ℝ)^2 < capacity (P m)^2 ∧
    0.176606601 * (m : ℝ)^3 < capacity (P m)^3 := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  constructor
  · apply lt_trans _ (pow_lt_pow_left₀ hu (by positivity) (by decide : (2:ℕ) ≠ 0))
    rw [mul_pow]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  · apply lt_trans _ (pow_lt_pow_left₀ hu (by positivity) (by decide : (3:ℕ) ≠ 0))
    rw [mul_pow]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

end Shannon
