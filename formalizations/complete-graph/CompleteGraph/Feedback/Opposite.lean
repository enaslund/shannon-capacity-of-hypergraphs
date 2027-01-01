module

public import CompleteGraph.ProfileProduct

@[expose] public section

/-!
# The two nonzero signs

At weights (0,1,1) only the two signs are active. Every triple of
them is weak, so the coordinate can be forgotten. This is the
opposite-sign comparison from Shannon.FlowerForms, applied here
to a Table with an arbitrary target.
-/

namespace Shannon.Complete.Profiles
open Tensor Target Flower.Wide Flower.Stream

theorem signs {T : Graph} (V : Global T) : A V 0 1 1 ≤ 1 := by
  conv_rhs => rw [← Binary.atom_price V 1 zero_lt_one]
  refine signed.of_active V _ (fun _ => ()) ?_ ?_
  · have ne (i : {i // (0:ℝ) < ![0,1,1] i}) : i.val ≠ 0 := by
      intro e
      have j := i.property
      rw [e] at j
      exact lt_irrefl _ j
    exact fun i j k _ => .inr (.inl ⟨ne i,ne j,ne k⟩)
  · rintro ⟨i,h⟩
    fin_cases i
    · exact (lt_irrefl _ h).elim
    · rfl
    · rfl

theorem opposite {b : Book} (l : List (ℕ × ℕ × ℕ)) : Proven b (batch Book.complete b l) := by
  refine many (fun M i => ?_) l
  refine Quote.Valid.mono (M.form .tri (2*i) (u := ![0,1,1]) ?_) (signs M.V)
  change ∀ j : Fin 3, M.Valid (![.idle,1,1] j) (![0,1,1] j)
  intro j
  fin_cases j
  · exact le_rfl
  · exact Quote.Valid.one
  · exact Quote.Valid.one

end Shannon.Complete.Profiles
