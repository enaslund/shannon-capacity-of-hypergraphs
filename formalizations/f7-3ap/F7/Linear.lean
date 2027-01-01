module

public import F7.Trial

/-!
# From a rule to a strict linear inequality

At the trial point demand that the output strictly exceeds the input.
If a price vector satisfies the opposite inequality, the logarithm of
the price ratio must strictly separate the two coefficient vectors.
-/

@[expose] public section
namespace Shannon.Seven
open Real

private lemma prod_pos {v : ℕ → ℝ} (hv : ∀ i, 0 < v i) (l : List ℕ) :
    0 < (l.map v).prod := by
  apply List.prod_pos
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact hv i

private noncomputable def initial (l : List ℕ) :=
  ((l.map trial).prod : ℝ) / scale ^ l.length

private lemma init_pos (l : List ℕ) : 0 < initial l := by
  rw [initial, Nat.cast_list_prod, List.map_map]
  exact div_pos (prod_pos (fun i => Nat.cast_pos.mpr (trial_pos i)) _) (pow_pos scale_pos _)

private lemma log_input {v : ℕ → ℝ} (hv : ∀ i, 0 < v i)
    (hL : ∀ i ≥ 21, direction trial v i = 0) (l : List ℕ) :
    dot (fun i => l.count i) (direction trial v) =
      log ((l.map v).prod / initial l) := by
  induction l with
  | nil => simp [dot, initial]
  | cons a l ih =>
    have count : (fun i => (a :: l).count i) = fun i => l.count i + spike a 1 i := by
      funext i
      simp only [List.count_cons, spike, beq_iff_eq]
      by_cases e : a = i
      · subst i; rfl
      · simp [e, Ne.symm e]
    have hp : 0 < (trial a : ℝ) := Nat.cast_pos.mpr (trial_pos a)
    rw [count, dot_add, dot_spike _ _ _ hL, ih, Nat.cast_one, one_mul, direction,
      ← log_mul (div_pos (prod_pos hv l) (init_pos l)).ne' (div_pos (mul_pos (hv a) scale_pos) hp).ne']
    congr 1
    simp only [initial, List.map_cons, List.prod_cons, List.length_cons, Nat.cast_mul, pow_succ]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring

/-- Integer data for one separating inequality. -/
structure Line where
  input : List ℕ
  radix : ℕ
  jet : Jet

def Rule.line (R : Rule) (B : ℕ) : Line := ⟨R.input, B, R.output.jet B trial⟩

namespace Line

def incoming (t : Line) (i : ℕ) := t.jet.w * t.input.count i

def outgoing (t : Line) := Coeff.get t.radix t.jet.g

def passes (t : Line) : Bool :=
  decide (t.jet.d * t.jet.w < t.radix ∧
    (t.input.map trial).prod * scale ^ t.jet.d < t.jet.w * scale ^ t.input.length)

def Separates (L : ℕ → ℝ) (t : Line) := dot t.outgoing L < dot t.incoming L

end Line

lemma Rule.separates {R : Rule} {B : ℕ} {v : ℕ → ℝ} (hv : ∀ i, 0 < v i)
    (hL : ∀ i ≥ 21, direction trial v i = 0) (h : R.Holds v) (hp : (R.line B).passes) :
    (R.line B).Separates (direction trial v) := by
  let J := R.output.jet B trial
  let A := initial R.input
  let P := (R.input.map v).prod
  have ha : 0 < A := init_pos _
  have hP : 0 < P := prod_pos hv _
  have hB : J.d * J.w < B ∧
      (R.input.map trial).prod * scale ^ J.d < J.w * scale ^ R.input.length :=
    of_decide_eq_true hp
  have strict : A * (scale : ℝ) ^ J.d < J.w := by
    unfold A initial
    rw [div_mul_eq_mul_div, div_lt_iff₀ (pow_pos scale_pos _)]
    exact_mod_cast hB.2
  have ht := ((E.fits trial_pos hv hL B R.output).decode hB.1).bound _ (div_pos ha hP)
  have lt : (J.w : ℝ) * (1 + log (A / P)) +
      dot (Coeff.get B J.g) (direction trial v) < J.w := by
    refine ht.trans_lt (lt_of_le_of_lt ?_ strict)
    calc
      _ ≤ A / P * (P * (scale : ℝ) ^ J.d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (pow_pos scale_pos _).le)
          (div_pos ha hP).le
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hP.ne']
  change dot (Coeff.get B J.g) (direction trial v) <
    dot (fun i => J.w * R.input.count i) (direction trial v)
  rw [dot_smul, log_input hv hL]
  rw [show A / P = (P / A)⁻¹ by rw [inv_div], log_inv] at lt
  change _ < (J.w : ℝ) * log (P / A)
  linarith only [lt]

end Shannon.Seven
