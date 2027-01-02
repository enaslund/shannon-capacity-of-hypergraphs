module

public import F5Lines.Weights
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Auxiliary alphabets

B is the two-class relation. H uses the four nonzero residues, in the
order 1, −1, 2, −2. For J the distinguished letter is 0, denoted h in
the construction. It can occur twice in a mixed reading.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines
open Box Finset

def ones (x : Fin 5 → Bool) : ℕ := ∑ i, (x i).toNat

def bitRel (x : Fin 5 → Bool) := ones x ≠ 2 ∧ ones x ≠ 4

theorem bit_diag (i : Bool) : bitRel (fun _ => i) := by
  cases i <;> simp [bitRel, ones]

abbrev bits := plain bitRel bit_diag

def bitWt (a b : ℝ) (i : Bool) : ℝ := if i then b else a

abbrev B (a b : ℝ) := bits.weigh (bitWt a b)

abbrev D := Fin 4

def digit : D → F := ![1, 4, 2, 3]

def w4 (a b e : ℝ) : D → ℝ := ![a, b, e, e]

abbrev four := zeroSum.pull digit

abbrev H (a b e : ℝ) := four.weigh (w4 a b e)

def zeros (x : Fin 5 → F) : ℕ := ∑ i, if x i = 0 then 1 else 0

def coarse (x : Fin 5 → F) := Z x ∧ (zeros x = 0 ∨ zeros x = 2 ∨ zeros x = 5)

theorem coarse_diag (i : F) : coarse (fun _ => i) :=
  ⟨zdiag i, by by_cases h : i = 0 <;> simp [zeros, h]⟩

abbrev five := plain coarse coarse_diag

def w5 (a b : ℝ) (i : F) := if i = 0 then a else b

abbrev J (a b : ℝ) := five.weigh (w5 a b)

theorem sign_test : ∀ a b c d e : Bool, Z ![digit (if a then 0 else 1),
    digit (if b then 0 else 1), digit (if c then 0 else 1),
    digit (if d then 0 else 1), digit (if e then 0 else 1)] →
    a = b ∧ a = c ∧ a = d ∧ a = e := by
  unfold Z
  simp only [Fin.sum_univ_five]
  decide +kernel

theorem eta5 {α : Type} (x : Fin 5 → α) : ![x 0, x 1, x 2, x 3, x 4] = x := by
  funext t
  fin_cases t <;> rfl

theorem signs {x : Fin 5 → Bool} (h : Z (fun t => digit (if x t then 0 else 1))) :
    Flat x := by
  have h' := sign_test (x 0) (x 1) (x 2) (x 3) (x 4)
    (by rw [eta5 (fun t => digit (if x t then 0 else 1))]; exact h)
  apply flat_iff.mpr
  funext t
  fin_cases t
  · rfl
  · exact h'.1.symm
  · exact h'.2.1.symm
  · exact h'.2.2.1.symm
  · exact h'.2.2.2.symm

namespace Price
variable (V : Price) {a b d e r : ℝ}

theorem B_pos (z : ℝ) : 0 < V.v (B 1 z) :=
  lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (V.letter (B 1 z) false))

theorem B_scale (hr : 0 ≤ r) : V.v (B r (r*z)) = r * V.v (B 1 z) :=
  V.scale (G := bits) hr fun i => by change Bool at i; cases i <;> simp [bitWt]

theorem H_lower (a b e : ℝ) : a+b ≤ V.v (H a b e) := by
  have h : (H a b e).Indep (fun i : Bool => if i then (0 : D) else (1 : D)) :=
    fun _ hi => signs hi
  apply le_trans _ (V.code h)
  rw [Fintype.sum_bool]
  exact add_le_add (le_max_left ..) (le_max_left ..)

theorem J_scale (hr : 0 ≤ r) : V.v (J (r*a) (r*b)) = r * V.v (J a b) :=
  V.scale (G := five) hr fun i => by simp [w5, mul_ite]

/-- Raising only the distinguished weight by u raises the price by at most u. -/
theorem J_change (h : a ≤ b) : V.v (J b d) ≤ V.v (J a d) + (b-a) := by
  have h' : V.v (J b d) ≤ V.v (J a d) + V.v (J (b-a) 0) := by
    apply V.subadd (G := five)
    intro i
    unfold w5
    split <;> linarith
  refine h'.trans (add_le_add le_rfl ((V.total _).trans ?_))
  change ∑ i : F, max (w5 (b-a) 0 i) 0 ≤ _
  rw [sum_eq_single 0]
  · simp [w5, sub_nonneg.mpr h]
  · intro i _ hi
    simp [w5, hi]
  · simp

end Price

/-- Bonus at a prescribed ratio. -/
def Gain (V : Price) (h δ : ℝ) := h + 2 + δ ≤ V.v (J h 1)

theorem Gain.apply {V : Price} {h δ a d : ℝ} (g : Gain V h δ)
    (hd : 0 ≤ d) (e : a ≤ h*d) : a + (2+δ)*d ≤ V.v (J a d) := by
  have h' := (mul_le_mul_of_nonneg_left g hd)
  rw [← V.J_scale hd, mul_one, mul_comm d h] at h'
  linarith [V.J_change (d := d) e]

end Shannon.Lines
