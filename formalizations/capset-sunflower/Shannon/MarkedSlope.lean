module

public import Shannon.Contacts

@[expose] public section

/-!
# Adding a relatively large center to the signed valuation

If the ratio of center to arm increases, comparing with the endpoint
`(0,1,1)` pays for the entire new arm and the center at the slope
of the secant from that endpoint. The first cut has arm-to-center
ratio at most three, so we can charge it at a better rate than the
uniform bound used later.
-/

noncomputable section
namespace Shannon.Axial
open Tensor Target

lemma signed_endpoint {T : Graph} (V : Global T) : A V 0 1 1 ≤ 1 := by
  apply le_of_forall_pos_le_add
  intro ε he
  rw [add_comm]
  refine le_trans ?_ (Layer.pair_le V he zero_lt_one)
  apply signed.mono V
  · intro i; fin_cases i <;> simp [he.le]
  · intro i; fin_cases i <;> simp [he.le]

/-- Slope from the endpoint to the point with arm-to-center ratio three. -/
def secant (V : Global cap) := A V 1 3 3 - 3

lemma secant_bounds (V : Global cap) : rate V ≤ secant V ∧ secant V ≤ 1 := by
  unfold secant
  constructor
  · linarith only [rate_line V one_pos (by norm_num : (0 : ℝ) < 3)]
  · linarith only [Layer.pair_le V one_pos (by norm_num : (0 : ℝ) < 3)]

def centerRate (V : Global cap) (d : ℕ) := if d = 0 then secant V else rate V

/-- Marks reaching the center are paid at the current rate. The other
marks retain the rate proved one rank lower. -/
def markRate (V : Global cap) : ℕ → ℝ
  | 0 => rate V
  | d + 1 =>
    let x : ℝ := 1 / 2 ^ (d + 1)
    2 * x * centerRate V d + (1 - 2 * x) * markRate V d

lemma mark_bounds (V : Global cap) (d : ℕ) : 0 ≤ markRate V d ∧ markRate V d ≤ 1 := by
  have h : 0 ≤ rate V := by linarith [rate_lower V]
  induction d with
  | zero => exact ⟨h, rate_le V⟩
  | succ d ih =>
    have c : 0 ≤ centerRate V d ∧ centerRate V d ≤ 1 := by
      unfold centerRate
      split
      · exact ⟨h.trans (secant_bounds V).1, (secant_bounds V).2⟩
      · exact ⟨h, rate_le V⟩
    let x : ℝ := 1 / 2 ^ (d + 1)
    have hx : x ≤ 1 / 2 := by
      unfold x
      gcongr
      exact le_self_pow₀ (by norm_num) (by omega)
    have h₁ : 0 ≤ 2 * x := by unfold x; positivity
    have h₂ : 0 ≤ 1 - 2 * x := by linarith
    exact ⟨add_nonneg (mul_nonneg h₁ c.1) (mul_nonneg h₂ ih.1),
      (add_le_add (mul_le_of_le_one_right h₁ c.2)
        (mul_le_of_le_one_right h₂ ih.2)).trans (by linarith)⟩

variable {a b e h s t : ℝ}

lemma center_line (V : Global cap) {d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : d = 0 → b ≤ 3 * a) : centerRate V d * a + b ≤ A V a b b := by
  unfold centerRate
  split
  next e =>
    have hg : 0 ≤ 3 * a - b := sub_nonneg.mpr (h e)
    have u : a * A V 1 3 3 ≤ 1 * A V a b b + (3 * a - b) * A V 0 1 1 := by
      rw [A, ← signed.scale V _ ha.le, A, A]
      refine signed.mix V (by intro i; fin_cases i <;> simp [ha.le, hb.le])
        (by intro i; fin_cases i <;> norm_num) zero_le_one hg ?_
      intro i
      fin_cases i <;> simp <;> linarith
    unfold secant
    linarith only [u, mul_le_of_le_one_right hg (signed_endpoint V)]
  next => exact rate_line V ha hb

theorem signed_increment (V : Global cap) {d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h₀ : d = 0 → b ≤ 3 * a)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (he : 0 ≤ e) (hh : 0 ≤ h) (r : a * h ≤ b * e) :
    s * A V a b b + t * (centerRate V d * e + h) ≤
      A V (s * a + t * e) (s * b + t * h) (s * b + t * h) := by
  let X := s * a + t * e
  let Y := s * b + t * h
  have hx : 0 ≤ X := by unfold X; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hd : 0 ≤ b * X - a * Y := by unfold X Y; linarith only [mul_le_mul_of_nonneg_left r ht]
  have comp : X * A V a b b ≤ a * A V X Y Y + (b * X - a * Y) * A V 0 1 1 := by
    rw [A, ← signed.scale V _ hx, A, A]
    apply signed.mix V _ _ ha.le hd
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i; fin_cases i <;> simp [hx, hy]
    · intro i; fin_cases i <;> simp
  have bound := mul_le_mul_of_nonneg_left (signed_endpoint V) hd
  have slope := mul_le_mul_of_nonneg_left (center_line V ha hb h₀) (mul_nonneg ht he)
  apply le_of_mul_le_mul_left _ ha
  change _ ≤ a * A V X Y Y
  unfold X Y at comp bound ⊢
  linarith only [comp, bound, slope]

end Shannon.Axial
