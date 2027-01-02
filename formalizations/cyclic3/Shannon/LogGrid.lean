module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Certifying small logarithmic lower bounds by integer powers

Represent a lower bound on log₂(a/b) in units of 2⁻⁷², with a fixed
offset to use natural numbers. The twelve fractional digits in base 64
require twelve small integer powers. Each entry of the root table divided
by S is an upper bound on the corresponding root of two. The entire
table is checked by raising to the 64th power.
-/

@[expose] public section
namespace Shannon.LogGrid

def S : ℕ := 2^100

/-- Finest root first. -/
def roots : List ℕ :=
  [1267650600228229401496889270656, 1267650600228229401508611383264,
   1267650600228229402258826590162, 1267650600228229450272599831668,
   1267650600228232523154087288060, 1267650600228429187569284512615,
   1267650600241015710141970346348, 1267650601046553155053805005361,
   1267650652600950694130802912663, 1267653952086754290301021227725,
   1267865137042238223387869669149, 1281454410227724375900157682936]

def top (xs : List ℕ) := xs.headD (2*S)

def valid : List ℕ → Bool
  | [] => true
  | x :: xs => decide (0 < x ∧ top xs * S^63 ≤ x^64) && valid xs

theorem roots_valid : valid roots := by decide +kernel

def upper : List ℕ → ℕ → ℕ × ℕ
  | [], k => (2^k, 1)
  | x :: xs, k =>
    let t := upper xs (k/64)
    (t.1 * x^(k%64), t.2 * S^(k%64))

def offset : ℕ := 128 * 64^roots.length

def check (a b k : ℕ) : Bool :=
  let t := upper roots k
  decide (0 < b ∧ t.1 * b ≤ (a * 2^128) * t.2)

noncomputable section
open Real

def unit (xs : List ℕ) := log 2 / (64:ℝ)^xs.length

lemma unit_pos (xs : List ℕ) : 0 < unit xs :=
  div_pos (log_pos (by norm_num)) (by positivity)

lemma coarser (x : ℕ) (xs : List ℕ) : 64 * unit (x::xs) = unit xs := by
  simp only [unit, List.length_cons, pow_succ]
  field_simp

private lemma S_pos : 0 < (S:ℝ) := by unfold S; positivity

private theorem root_bound {xs : List ℕ} (h : valid xs) :
    0 < (top xs : ℝ) ∧ unit xs ≤ log (top xs / (S:ℝ)) := by
  have hs := S_pos
  induction xs with
  | nil =>
    simp [top,unit]
    field_simp
    exact ⟨by unfold S; positivity, le_rfl⟩
  | cons x xs ih =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ht,hu⟩ := ih h.2
    have hx : 0 < (x : ℝ) := by exact_mod_cast h.1.1
    refine ⟨hx, ?_⟩
    have he : (top xs : ℝ) * S^63 ≤ (x:ℝ)^64 := by exact_mod_cast h.1.2
    have hl := log_le_log (by positivity) he
    rw [log_mul ht.ne' (by positivity), log_pow, log_pow] at hl
    rw [log_div ht.ne' hs.ne'] at hu
    change unit (x::xs) ≤ log (x / (S:ℝ))
    rw [log_div hx.ne' hs.ne']
    norm_num only [Nat.cast_ofNat] at hl
    linarith [coarser x xs]

private theorem upper_bound {xs : List ℕ} (h : valid xs) (k : ℕ) :
    let t := upper xs k
    0 < (t.1:ℝ) ∧ 0 < (t.2:ℝ) ∧ (k:ℝ) * unit xs ≤ log (t.1 / (t.2:ℝ)) := by
  dsimp only
  induction xs generalizing k with
  | nil => simp [upper, unit, log_pow]
  | cons x xs ih =>
    have e := root_bound h
    simp only [valid, Bool.and_eq_true] at h
    obtain ⟨ha,hb,hu⟩ := ih h.2 (k/64)
    have hx : 0 < (x:ℝ) := e.1
    have hs := S_pos
    have hr : unit (x::xs) ≤ log (x / (S:ℝ)) := e.2
    simp only [upper, Nat.cast_mul, Nat.cast_pow]
    refine ⟨by positivity, by positivity, ?_⟩
    rw [mul_div_mul_comm, ← div_pow, log_mul (by positivity) (by positivity), log_pow]
    apply le_trans _ (add_le_add hu (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (k%64))))
    rw [← coarser x xs]
    have hd : (↑(k%64) : ℝ) + 64 * ↑(k/64) = k := by exact_mod_cast Nat.mod_add_div k 64
    exact le_of_eq (by linear_combination -unit (x::xs) * hd)

/-- A passing integer test certifies a real logarithm from below. -/
theorem sound {a b k : ℕ} (h : check a b k) :
    0 < (a:ℝ) ∧ 0 < (b:ℝ) ∧ ((k:ℝ) - offset) * unit roots ≤ log (a / (b:ℝ)) := by
  simp only [check, decide_eq_true_eq] at h
  obtain ⟨hu,hv,hl⟩ := upper_bound roots_valid k
  have hb : 0 < (b:ℝ) := by exact_mod_cast h.1
  have e : ((upper roots k).1 : ℝ) * b ≤
      (a * (2:ℝ)^128) * (upper roots k).2 := by exact_mod_cast h.2
  have ha : 0 < (a:ℝ) := by
    have ep := (mul_pos hu hb).trans_le e
    by_contra! he
    exact ep.not_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg he (by positivity)) hv.le)
  have hm := hl.trans (log_le_log (div_pos hu hv) ((div_le_div_iff₀ hv hb).mpr e))
  have hO : offset * unit roots = 128 * log 2 := by
    simp only [offset, unit, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    field_simp
  refine ⟨ha,hb,?_⟩
  rw [log_div (by positivity) hb.ne', log_mul ha.ne' (by positivity), log_pow] at hm
  rw [log_div ha.ne' hb.ne', sub_mul, hO]
  norm_num only [Nat.cast_ofNat] at hm
  linarith

end
end Shannon.LogGrid
