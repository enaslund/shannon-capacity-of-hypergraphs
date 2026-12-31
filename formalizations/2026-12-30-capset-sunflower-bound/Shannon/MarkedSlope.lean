module

public import Shannon.SignedLine
public import Shannon.AdmTiles

@[expose] public section

/-!
# Adding a relatively large center to the signed valuation

If the ratio of center to arm increases, comparing with the endpoint
`(0,1,1)` pays for the entire new arm and the center at the common
rate. There is no accumulation of losses across ranks.
-/

noncomputable section
namespace Shannon.Axial
open Tensor Target

lemma signed_endpoint {T : Graph} (V : Global T) : A V 0 1 1 ≤ 1 := by
  conv_rhs => rw [← Binary.atom_price V 1 zero_lt_one]
  refine signed.of_active V _ (fun _ => ()) ?_ ?_
  · have hn (i : {i // (0 : ℝ) < ![0,1,1] i}) : i.val ≠ 0 := by
      intro e
      have j := i.property
      rw [e] at j
      exact lt_irrefl _ j
    exact fun i j k _ => .inr (.inl ⟨hn i,hn j,hn k⟩)
  · rintro ⟨i,h⟩
    fin_cases i
    · exact (lt_irrefl _ h).elim
    · rfl
    · rfl

variable {V : Global cap} {a b e h s t : ℝ}

theorem signed_increment (V : Global cap) (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (he : 0 ≤ e) (hh : 0 ≤ h) (r : a*h ≤ b*e) :
    s*A V a b b + t*(rate V*e+h) ≤ A V (s*a+t*e) (s*b+t*h) (s*b+t*h) := by
  let X := s*a+t*e
  let Y := s*b+t*h
  have hx : 0 ≤ X := by unfold X; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hd : 0 ≤ b*X-a*Y := by unfold X Y; linarith only [mul_le_mul_of_nonneg_left r ht]
  have comp : X*A V a b b ≤ a*A V X Y Y + (b*X-a*Y)*A V 0 1 1 := by
    rw [A,← signed.scale V _ hx,A,A]
    apply signed.mix V _ _ ha.le hd
    · intro i; fin_cases i <;> simp <;> linarith
    · intro i; fin_cases i <;> simp [hx,hy]
    · intro i; fin_cases i <;> simp
  have bound := mul_le_mul_of_nonneg_left (signed_endpoint V) hd
  have slope := mul_le_mul_of_nonneg_left (rate_line V ha hb) (mul_nonneg ht he)
  apply le_of_mul_le_mul_left _ ha
  change _ ≤ a*A V X Y Y
  unfold X Y at comp bound ⊢
  linarith only [comp,bound,slope]

end Shannon.Axial
