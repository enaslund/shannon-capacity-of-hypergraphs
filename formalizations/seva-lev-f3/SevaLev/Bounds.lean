module

public import SevaLev.Hill
public import SevaLev.Transfer

/-!
# Binary substitution

Use the zero word in the first part, and the ten masks in the second.
A weak triple cannot have exactly two entries from the second part,
because their singleton supports intersect.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lev

theorem masks {z : ℝ} (hz : 0 < z) : sunflower 1 (10*z^3) ≤ sunflower 1 z ^ 6 := by
  obtain ⟨w, hw, size, meet⟩ := Design.ten_words
  let P (b : Fin 2) (x : Fin 6 → Fin 2) := if b = 0 then x = 0 else x ∈ Set.range w
  let u (x : Fin 6 → Fin 2) := ∏ j, ![(1 : ℝ),z] (x j)
  have inner (b) : Supports (cube S2 6) u (P b) (![1,10*z^3] b) := by
    fin_cases b
    · exact Supports.point (x := 0) (by simp [P]) zero_le_one (by simp [u])
    · change Supports _ _ (P 1) (10*z^3)
      rw [show 10*z^3 = ∑ _ : Fin 10, z^3 by simp]
      refine Supports.fibers (P := fun i x => x = w i) ?_ ?_ ?_
      · intro i
        refine Supports.point rfl (by positivity) ?_
        have e (b : Fin 2) : ![1,z] b = z^b.val := by fin_cases b <;> simp
        simp only [u, e, Finset.prod_pow_eq_pow_sum, size]
      · rintro i x rfl
        exact (show w i ∈ Set.range w from ⟨i,rfl⟩)
      · rintro i j k _ _ _ rfl rfl rfl h
        exact hw i j k h
  apply at_sunflower (z := 10*z^3) (by positivity)
    (P := fun t => t ≤ sunflower 1 z ^ 6) isClosed_Iic
  intro t ht
  apply cube_bound S2_diag (bin_nonneg hz) (hz.trans_le (sunflower_ge hz))
  refine Supports.substitute ht inner (fun _ _ _ => trivial) ?_
  intro i j k x y v hx hy hv h
  by_contra bad
  have test : ∀ a b c, ¬ S2 a b c → a = 0 ∧ b = 1 ∧ c = 1 ∨
      a = 1 ∧ b = 0 ∧ c = 1 ∨ a = 1 ∧ b = 1 ∧ c = 0 := by unfold S2; decide
  rcases test i j k bad with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp only [P, ite_true, one_ne_zero, ite_false, Set.mem_range] at hx hy hv
  · obtain ⟨a,rfl⟩ := hy
    obtain ⟨b,rfl⟩ := hv
    obtain ⟨j,e,f⟩ := meet a b
    exact h j (by rw [hx,e,f]; rfl)
  · obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hv
    obtain ⟨j,e,f⟩ := meet a b
    exact h j (by rw [hy,e,f]; rfl)
  · obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    obtain ⟨j,e,f⟩ := meet a b
    exact h j (by rw [hv,e,f]; rfl)

theorem expanded {z : ℝ} (hz : 0 < z) : 786*z^14 + 212*z^12 ≤ sunflower 1 z ^ 18 := by
  obtain ⟨w, hw, count⟩ := Design.design_words
  rw [← count z]
  simpa only [mass, Fintype.card_fin, sunflower] using mass_bound S2_diag (bin_nonneg hz) hw

/-!
## Iterating the elementary constructions

The bounds in this file can take any capset lower bound as input.
The final criterion uses only rational operations.
-/

local notation "L" => capacity L3
local notation "C" => capacity C3

variable {a b c t k z : ℝ}

private lemma step_masks (n : ℕ) (ha : 0 < a) (h : sunflower 1 a ≤ b ^ n) :
    sunflower 1 (10*a^3) ≤ b ^ (n*6) := by
  rw [pow_mul]
  exact (masks ha).trans (pow_le_pow_left₀ (ha.trans_le (sunflower_ge ha)).le h 6)

lemma third (hz : 0 < z) : sunflower 1 (10^13*z^27) ≤ sunflower 1 z ^ 216 := by
  have s := step_masks 6 (by positivity) (masks hz)
  have u := step_masks 36 (by positivity) s
  convert! u using 2
  ring

theorem fourth (hz : 0 < z) : 10^40*z^81 ≤ sunflower 1 z ^ 1296 := by
  have h := step_masks 216 (by positivity) (third hz)
  have v := (sunflower_ge (by positivity)).trans h
  convert! v using 1
  ring

theorem heights (hz : 0 < z) :
    786*(10^13*z^27)^14 + 212*(10^13*z^27)^12 ≤ sunflower 1 z ^ 3888 := by
  have p : 0 < 10^13*z^27 := by positivity
  rw [show 3888 = 216*18 by decide, pow_mul]
  exact (expanded p).trans (pow_le_pow_left₀ (p.trans_le (sunflower_ge p)).le
    (third hz) 18)

/-- A sufficient condition expressed using only rational operations. -/
lemma threshold (hc : 0 < c) (hC : c ≤ C) (hk : 0 < k) (hz : 0 < z)
    (a : t^8 < 27*c^3*(6*k+1)) (b : t^6 < 9*c^2*(1+2*k/z))
    (h : k ≤ sunflower 1 z) : t < L := by
  have := C_pos
  rcases weighted hz with u|u
  · apply lt_of_pow_lt_pow_left₀ 8 L_pos.le
    exact (a.trans_le (by gcongr : _ ≤ 27*C^3*(6*sunflower 1 z+1))).trans_le u
  · apply lt_of_pow_lt_pow_left₀ 6 L_pos.le
    exact (b.trans_le (by gcongr : _ ≤ 9*C^2*(1+2*sunflower 1 z/z))).trans_le u

theorem mask_threshold (hc : 0 < c) (hC : c ≤ C) (hk : 0 < k) (hz : 0 < z)
    (a : t^8 < 27*c^3*(6*k+1)) (b : t^6 < 9*c^2*(1+2*k/z))
    (h : k^1296 ≤ 10^40*z^81) : t < L :=
  threshold hc hC hk hz a b (le_of_pow_le_pow_left₀ (by decide : (1296 : ℕ) ≠ 0)
    (hz.le.trans (sunflower_ge hz)) (h.trans (fourth hz)))

theorem design_threshold (hc : 0 < c) (hC : c ≤ C) (hk : 0 < k) (hz : 0 < z)
    (a : t^8 < 27*c^3*(6*k+1)) (b : t^6 < 9*c^2*(1+2*k/z))
    (h : k^3888 ≤ 786*(10^13*z^27)^14 + 212*(10^13*z^27)^12) : t < L :=
  threshold hc hC hk hz a b (le_of_pow_le_pow_left₀ (by decide : (3888 : ℕ) ≠ 0)
    (hz.le.trans (sunflower_ge hz)) (h.trans (heights hz)))

/-!
## Rational comparisons

The short and long capset inputs are hypotheses. The last comparison
uses only the 112-point cap proved in this package.
-/

set_option exponentiation.threshold 4000

theorem basic_input (h : 2.2454031561 ≤ C) : 2.60791299 < L := by
  apply lt_of_pow_lt_pow_left₀ 8 L_pos.le
  exact lt_of_lt_of_le (by norm_num : (2.60791299 : ℝ)^8 < 189*2.2454031561^3)
    ((by gcongr : 189*2.2454031561^3 ≤ 189*C^3).trans eight)

theorem mask_input (h : 2.2454031561 ≤ C) : 2.60879463 < L := by
  apply mask_threshold (k := 1.003158982) (z := 0.337356517) (by norm_num) h <;> norm_num

theorem design_input (h : 2.2454031561 ≤ C) : 2.60900193 < L := by
  apply design_threshold (k := 1.003902855) (z := 0.337418714) (by norm_num) h <;> norm_num

theorem design_short (h : 2.24540232 ≤ C) : 2.60900157 < L := by
  apply design_threshold (k := 1.003902865) (z := 0.337418752) (by norm_num) h <;> norm_num

theorem unconditional : 2.58729124 < L := by
  have hc : 2.195514638 ≤ C := by
    apply le_of_pow_le_pow_left₀ (by decide : (6 : ℕ) ≠ 0) C_pos.le
    exact le_trans (by norm_num) Hill.cap
  apply design_threshold (k := 1.00455345) (z := 0.339695464) (by norm_num) hc <;> norm_num

end Shannon.Lev
