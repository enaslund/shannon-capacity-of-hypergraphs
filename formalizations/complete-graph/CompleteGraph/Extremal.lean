module

public import CompleteGraph.FiniteWords

/-!
# Two descriptions of the extremal problems

The code model allows an arbitrary finite index type. For complete triples
the map from indices to words is injective, so we recover the supremum
over lengths of the roots of the finite maxima. Both the word and uniform
set problems have genuine maxima.
-/

public section
noncomputable section
namespace Shannon.Complete
open Filter

/-- The largest uniform family is attained even though the size of the
ground set is unrestricted. -/
theorem M₃_greatest (r : ℕ) : IsGreatest (Uniform.sizes r) (M₃ r) :=
  ⟨M₃_attained r, fun _ h => le_csSup (Uniform.bounded r) h⟩

/-- The value at length zero is excluded in the supremum. -/
theorem k_eq_sup_alpha (n : ℕ) [NeZero n] :
    k n = ⨆ d : ℕ, alphaRate n (d + 1) := by
  symm
  apply IsLUB.ciSup_eq
  constructor
  · rintro _ ⟨d, rfl⟩
    obtain ⟨ι, f, w, hw, e⟩ := alpha_attained n (d + 1)
    apply le_csSup (rates_bounded diag)
    exact ⟨d + 1, Nat.succ_pos d, ι, f, w, hw, by simp only [alphaRate, e]⟩
  · intro b hb
    exact le_of_tendsto ((alpha_limit n).comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall fun d => hb ⟨d, rfl⟩)

/-- Every binary word can be used. -/
theorem alpha_binary (d : ℕ) : alpha 2 d = 2 ^ d := by
  have e : Fintype.card (Fin d → Fin 2) = 2 ^ d := by simp
  have binary : ∀ x y z, K 2 x y z → x = y ∧ y = z := by unfold K; decide
  rw [← e]
  apply le_antisymm
  · obtain ⟨ι, _, w, hw, h⟩ := alpha_attained 2 d
    exact h.trans_le (Fintype.card_le_of_injective _ (hw.injective diag))
  · apply card_le_alpha (w := id)
    intro x y z h
    exact ⟨funext fun j => (binary _ _ _ (h j)).1, funext fun j => (binary _ _ _ (h j)).2⟩

theorem binary_le_alpha {n : ℕ} (hn : 2 ≤ n) (d : ℕ) : 2 ^ d ≤ alpha n d :=
  (alpha_binary d).symm.trans_le (alpha_mono hn d)

/-- At length one a third letter would make a weak triple. -/
theorem alpha_one {n : ℕ} (hn : 2 ≤ n) : alpha n 1 = 2 := by
  refine le_antisymm ?_ (by simpa using binary_le_alpha hn 1)
  obtain ⟨_, _, _, A, hA, hu, e⟩ := M₃_attained 1
  have h := Uniform.factorial_bound hA hu
  exact (alpha_le_M₃ n 1).trans (by simpa [e] using h)

end Shannon.Complete
