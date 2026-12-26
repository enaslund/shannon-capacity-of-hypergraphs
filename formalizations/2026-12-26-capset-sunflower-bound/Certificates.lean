module
public import Solution
public import Shannon.AdmFull
public import Shannon.WebCheck

@[expose] public section
/-!
# Optional certificate soundness and conditional numerical bounds

This module proves the score inequalities for arbitrary inputs. Only Records
evaluates the large certificates to discharge the numerical premises.
-/
namespace Shannon
local notation "Θ" => capacity

/-- Lean reads the target decimal as n / 10^k. Rounding the logarithm of
its reciprocal down bounds the logarithm of the target from above. -/
private theorem from_bits {n k : ℕ} {cut score : ℚ} {c : ℝ} (hc : 1 ≤ c)
    (pass : cut < score) (bound : (score : ℝ) ≤ rightBound c)
    (check : 0 < n ∧ -(Logarithm.logLower (10^k) n : ℚ) / Logarithm.scale ≤ cut) :
    OfScientific.ofScientific n true k < c := by
  obtain ⟨hn, hcut⟩ := check
  rw [NNRatCast.ofScientific_eq_ite, ite_eq_left rfl, NNRat.cast_divNat]
  apply Six.of_log (by positivity) (zero_lt_one.trans_le hc)
  have h := Logarithm.log_lower (show 0 < 10^k by positivity) hn
  rw [← inv_div (n:ℝ), rightBound, Real.log_inv, neg_div, ← rightBound] at h
  have he := (Rat.cast_lt (K := ℝ)).mpr (hcut.trans_lt pass)
  push_cast at he
  rw [neg_div] at he
  exact (le_neg.mp h).trans_lt (he.trans_le bound)

def sunflowerCut : ℚ := 0.662959677981394330038446100166360615635407354
def capsetCut : ℚ := 1.164922692619135214487180967293777149344918123
def admissibleCut : ℚ := 0.941776567445374275224372351917090784493119363
def extendedCut : ℚ := 1.164923758117555869131411252907192677316193305

theorem sunflower : 1.5 ≤ Θ S2 ∧
    (sunflowerBits [] = 0 ∧ 0.47 < sunflowerBits [([1,3],"","")]) ∧
    (∀ s, (sunflowerBits s : ℝ) ≤ rightBound (Θ S2)) ∧
    ∀ s, sunflowerCut < sunflowerBits s → 1.58332747855637138101253256047630 < Θ S2 := by
  refine ⟨Adm.sunflower_floor, by decide +kernel, sunflowerBits_le, fun s hs => ?_⟩
  exact from_bits (by linarith [Adm.sunflower_floor]) hs (sunflowerBits_le s) (by decide +kernel)

theorem capset : 268 ≤ Θ C3 ^ 7 ∧
    (capsetBits [] = 0 ∧ capsetBits [([1,2,0],"","")] = 1) ∧
    (1.5833 ≤ Θ S2 → Θ C3 ≤ 2.24222 →
      ∀ c, (capsetBits c : ℝ) ≤ rightBound (Θ C3)) ∧
    ∀ s c, sunflowerCut < sunflowerBits s → capsetCut < capsetBits c →
      2.24221200302626536194525780435111 < Θ C3 := by
  refine ⟨CapFull.elementary, by decide +kernel, capsetBits_le, fun s c hs hc => ?_⟩
  by_cases hi : Θ C3 ≤ 2.24222
  · have sun : 1.5833 ≤ Θ S2 := by linarith [sunflower.2.2.2 s hs]
    exact from_bits (one_le_capacity C3_diag) hc (capsetBits_le sun hi c) (by decide +kernel)
  · linarith

theorem admissible_two : 2 + Real.sqrt 2 ≤ Θ (Ak 2) ^ 2 ∧
    (Adm.bits [] = 0 ∧ 0.58 < Adm.bits [[[500000000000,0,500000000000],[1],[0],[0,0,1]]]) ∧
    (∀ a, (Adm.bits a : ℝ) ≤ rightBound (Θ (Ak 2))) ∧
    ∀ a, admissibleCut < Adm.bits a → 1.92089221313178541298726590874643 < Θ (Ak 2) := by
  refine ⟨Adm.square_floor, by decide +kernel, Adm.bits_le, fun a ha => ?_⟩
  exact from_bits (one_le_capacity (Ak_diag 2)) ha (Adm.bits_le a) (by decide +kernel)

theorem capset_conditional :
    (Web.bits [] = 0 ∧ Web.bits [([1,2,0],"","")] = 1) ∧
    (1.5833 ≤ Θ S2 → 2.24221200302626536194525780435111 < Θ C3 →
      Θ C3 ≤ 2.242214 → ∀ w, (Web.bits w : ℝ) ≤ rightBound (Θ C3)) ∧
    ∀ s c w, sunflowerCut < sunflowerBits s → capsetCut < capsetBits c →
      extendedCut < Web.bits w → 2.2422136590063321869 < Θ C3 := by
  refine ⟨by decide +kernel, Web.bits_le, fun s c w hs hc hw => ?_⟩
  by_cases hi : Θ C3 ≤ 2.242214
  · have sun : 1.5833 ≤ Θ S2 := by linarith [sunflower.2.2.2 s hs]
    have upper := Web.bits_le sun (capset.2.2.2 s c hs hc) hi w
    exact from_bits (one_le_capacity C3_diag) hw upper (by decide +kernel)
  · linarith

end Shannon
