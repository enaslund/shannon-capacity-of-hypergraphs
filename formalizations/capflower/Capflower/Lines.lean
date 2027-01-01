module

public import Capflower.Market

@[expose] public section

/-!
# Evaluating binary and ternary lines

Number the ternary lines by their contact index. Binary parity steps
also use the first coordinate alone or the initial slope at zero.
All the estimates hold for arbitrary positive weights.
-/

namespace Shannon.Capflower
open Tensor Target Tangent Axial

lemma balance {T : Graph} (V : Global T) {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    K V ((a+b)/2) ((a+b)/2) c ≤ K V a b c := by
  have h : K V ((a+b)/2) ((a+b)/2) c ≤ 1/2*K V a b c + 1/2*K V b a c := by
    apply ternary.mix V _ _ (by norm_num) (by norm_num)
    all_goals intro i; fin_cases i <;> simp <;> linarith
  rw [Trit.swap V hb ha] at h
  linarith

variable (b : Book)

/-- Codes 0 and 1 stand for the first coordinate and the initial slope. -/
def line (i : ℕ) (a c : Price) : Price :=
  match i with
  | 0 => a
  | 1 => c + a * Price.inverse (ref b) 5
  | j+2 => support b j a c

/-- Evaluate the ternary supporting line at (a, a, c). -/
def triple (i : ℕ) (a c : Price) : Price :=
  Grid.rest tritGrid i * IA b i * a + Grid.share tritGrid i * IB b i * c

def half (a : Price) := a * Price.fixed 1 2

variable (M : Market) {a c : Price} {u v : ℝ}

lemma half_ok (h : M.Valid b a u) : M.Valid b (half a) (u/2) := by
  simpa only [half,Nat.cast_one,Nat.cast_ofNat,mul_one_div] using
    h.mul (M.fixed b (by decide : 0 < 1) (by decide : 0 < 2))

lemma line_ok (i : ℕ) (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (line b i a c) (S M.V u v) := by
  unfold line
  split
  · exact ha.mono (ordered.lower M.V ![u,v] 0)
  · apply (hc.add (ha.mul (M.slope b))).mono
    rw [← div_eq_mul_inv]
    exact Parity.slope_lower M.V ha.pos.le hc.pos.le
  · exact ha.support hc _

lemma triple_ok (i : ℕ) (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (triple b i a c) (K M.V u u v) := by
  have h := (M.tr i).line ha.pos.le hc.pos.le
  simp only [div_eq_mul_inv] at h
  exact ((((M.trOther b _).mul (M.ia b _)).mul ha).add
    (((M.trWeight b _).mul (M.ib b _)).mul hc)).mono h

end Shannon.Capflower
