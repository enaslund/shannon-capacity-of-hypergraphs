module

public import Shannon.Tiles
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-!
# Integrating the two profiles

The stopping regions are x < 0 and x ≥ 10 for an endpoint, and
y < 0 and y ≥ 5 for a middle. In the interior a step can either
advance the state by a small affine drift or read another letter.
-/

namespace Shannon.Tests
noncomputable section
open MeasureTheory Set intervalIntegral

def profile (b : Bool) (x : ℝ) : ℝ :=
  if x < 0 then left b else (tile b ⌊x⌋₊).f (x - ⌊x⌋₊)

lemma profile_cell (b : Bool) (i : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    profile b (i + z) = (tile b i).f z := by
  have hx : 0 ≤ (i : ℝ) + z := by positivity
  unfold profile
  rw [ite_eq_right (not_lt.mpr hx), (Nat.floor_eq_iff hx).mpr (show (i : ℝ) ≤ i + z ∧
    i + z < (i : ℝ) + 1 by constructor <;> linarith), add_sub_cancel_left]

lemma before (b : Bool) {x : ℝ} (h : x < 0) : profile b x = left b := by simp [profile,h]

lemma after (b : Bool) {x : ℝ} (h : count b ≤ x) : profile b x = right b := by
  have h₀ := (Nat.cast_nonneg _).trans h
  have hi : count b ≤ ⌊x⌋₊ := Nat.le_floor h
  unfold profile
  rw [ite_eq_right (not_lt.mpr h₀)]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
  rw [hj, add_comm (count b)]
  cases b <;> simp [count,tile,Tile.f,right]

@[fun_prop]
lemma profile_meas (b : Bool) : Measurable (profile b) := by
  have h (p : Tile → ℝ) : Measurable (fun x : ℝ => p (tile b ⌊x⌋₊)) :=
    (measurable_of_countable (fun i => p (tile b i))).comp Nat.measurable_floor
  have g : Measurable (fun x : ℝ => x - (⌊x⌋₊ : ℝ)) :=
    measurable_id.sub ((measurable_of_countable Nat.cast).comp Nat.measurable_floor)
  have h₁ := (h Tile.d).add (g.mul (h Tile.e))
  have h₂ := (h Tile.c).add (g.mul h₁)
  have h₃ := (h Tile.b).add (g.mul h₂)
  exact Measurable.ite measurableSet_Iio measurable_const (((h Tile.a).add (g.mul h₃)).div_const _)

set_option maxHeartbeats 1200000 in
lemma profile_bound (b : Bool) (x : ℝ) : |profile b x| ≤ 10 := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [before b hx]
    cases b <;> norm_num [left]
  rcases le_or_gt (count b : ℝ) x with h | h
  · rw [after b h]
    cases b <;> norm_num [right]
  obtain ⟨i, hi, z, hz, hz', rfl⟩ :
      ∃ i : ℕ, i < count b ∧ ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧ x = i + z :=
    ⟨⌊x⌋₊, (Nat.floor_lt hx).mpr h, x - ⌊x⌋₊, sub_nonneg.mpr (Nat.floor_le hx),
      by linarith [Nat.lt_floor_add_one x], by ring⟩
  rw [profile_cell b i hz hz', abs_le]
  have h1 := pow_le_one₀ hz hz'.le (n := 2)
  have h2 := pow_le_one₀ hz hz'.le (n := 3)
  have h3 := pow_le_one₀ hz hz'.le (n := 4)
  cases b <;> simp [count] at hi <;> interval_cases i <;>
    norm_num [tile, Tile.f] <;> constructor <;>
    linarith only [hz,hz',h1,h2,h3,pow_nonneg hz 2,pow_nonneg hz 3,pow_nonneg hz 4]

lemma profile_int (b : Bool) (x y : ℝ) : IntervalIntegrable (profile b) volume x y :=
  (intervalIntegrable_const (c := (10 : ℝ))).mono_fun (profile_meas _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using profile_bound b z)

private lemma Tile.deriv (p : Tile) (x : ℝ) : HasDerivAt p.prim (p.f x) x := by
  have h := hasDerivAt_id' x
  have d₁ := (h.mul_const (12*p.e)).const_add (15*p.d)
  have d₂ := (h.fun_mul d₁).const_add (20*p.c)
  have d₃ := (h.fun_mul d₂).const_add (30*p.b)
  have d₄ := (h.fun_mul d₃).const_add (60*p.a)
  convert ((h.fun_mul d₄).const_add p.j).div_const 6000000000 using 1
  · rfl
  unfold Tile.f
  ring

private lemma integrate_cell (b : Bool) (i : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (∫ t in (i : ℝ)..i+z, profile b t) = (tile b i).prim z - (tile b i).prim 0 := by
  have hc : Continuous (tile b i).f := by unfold Tile.f; fun_prop
  rw [← integral_eq_sub_of_hasDerivAt (fun x _ => (tile b i).deriv x)
    (hc.intervalIntegrable _ _)]
  trans ∫ t in (i : ℝ)..i+z, (tile b i).f (t - i)
  · apply integral_congr_Ioo_of_le (by linarith)
    intro x hx
    obtain ⟨h₁,h₂⟩ := hx
    simpa only [add_sub_cancel] using profile_cell b i
      (z := x-i) (by linarith) (by linarith)
  · rw [integral_comp_sub_right, sub_self, add_sub_cancel_left]

lemma integrate (b : Bool) (i : ℕ) (hi : i < count b) :
    (∫ t in (0 : ℝ)..i, profile b t) = (tile b i).prim 0 := by
  induction i with
  | zero => cases b <;> norm_num [tile, Tile.prim]
  | succ i ih =>
    rw [Nat.cast_succ, ← integral_add_adjacent_intervals (profile_int b 0 i) (profile_int _ _ _),
      ih (by omega), integrate_cell b i zero_le_one le_rfl, ← join b i hi]
    ring

lemma q_eq (b : Bool) (i j : ℕ) (hi : i < count b) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    q b i j z = ∫ t in (0 : ℝ)..i+z-j, profile b t := by
  unfold q
  split
  · next h =>
      rw [show (i : ℝ) + z - j = ↑(i-j) + z by rw [Nat.cast_sub h]; ring,
        ← integral_add_adjacent_intervals (profile_int b 0 (i-j : ℕ)) (profile_int _ _ _),
        integrate b _ (by omega), integrate_cell b _ hz hz'.le]
      ring
  · next h =>
      have he : (i : ℝ) + z - j ≤ 0 := by
        have : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
        linarith
      rw [integral_symm, integral_congr_Ioo_of_le (g := fun _ => left b) he
        (fun _ hx => before b hx.2), intervalIntegral.integral_const, smul_eq_mul]
      ring

def hits (b : Bool) (s : ℝ) :=
  ((∫ t in s-3..s, profile b t) + left b * ∫ t in s-3..s-1, profile b t) / 2

lemma drift_pos (s : ℝ) (hs : 0 ≤ s) : 0 < drift s := by unfold drift; positivity

lemma profile_step (b : Bool) {s : ℝ} (hs : 0 ≤ s) (ht : s < count b) :
    (1.591 + left b) * profile b s ≤ hits b s +
      1000000000 * (profile b (s + drift s) - profile b s) := by
  obtain ⟨i, hi, z, hz, hz', rfl⟩ :
      ∃ i : ℕ, i < count b ∧ ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧ s = i + z :=
    ⟨⌊s⌋₊, (Nat.floor_lt hs).mpr ht, s - ⌊s⌋₊, sub_nonneg.mpr (Nat.floor_le hs),
      by linarith [Nat.lt_floor_add_one s], by ring⟩
  have he : hit b i z = hits b (i + z) := by
    have h (u : ℝ) := integral_add_adjacent_intervals (profile_int b 0 (i+z-3))
      (profile_int b (i+z-3) u)
    unfold hit hits
    rw [q_eq b i 0 hi hz hz', q_eq b i 3 hi hz hz', q_eq b i 1 hi hz hz',
      Nat.cast_zero, Nat.cast_ofNat, Nat.cast_one, sub_zero, ← h (i+z), ← h (i+z-1)]
    ring
  rw [← he, profile_cell b i hz hz']
  refine (step b i hi z hz hz'.le).trans ?_
  gcongr
  let δ := drift (i+z)
  have hd : 0 < δ := drift_pos _ hs
  have hd' : δ ≤ 1/10000000 := by
    have : (count b : ℝ) ≤ 10 := by cases b <;> norm_num [count]
    unfold δ drift
    linarith
  rcases lt_or_ge (z + δ) 1 with h | h
  · rw [add_assoc, profile_cell b i (by linarith : 0 ≤ z + δ) h]
  · have hx := cross b i hi (z := z+δ-1) (by linarith) (by linarith)
    rw [show (i : ℝ) + z + drift (i+z) = ↑(i+1) + (z+δ-1) by push_cast; unfold δ; ring,
      profile_cell b (i+1) (by linarith) (by linarith)]
    rwa [add_sub_cancel] at hx

end
end Shannon.Tests

