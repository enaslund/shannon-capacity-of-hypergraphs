module

public import CompleteGraph.Gap

@[expose] public section

/-!
# Completing a four-letter symbol by a sign

The four nonzero directions in the ternary plane give a comparison
between k₄ and k₃. Each word admits 2^d independent choices of signs.
The comparison does not use a numerical capset theorem.
-/

noncomputable section
namespace Shannon.Complete
namespace Projective

def plane : Fin 4 → Fin 2 → Fin 2 → Fin 3 :=
  ![![![0,1],![0,2]], ![![1,0],![2,0]], ![![1,1],![2,2]], ![![1,2],![2,1]]]

set_option maxHeartbeats 2000000 in
theorem projects : ∀ x y z a b c,
    (∀ i, K 3 (plane x a i) (plane y b i) (plane z c i)) →
      K 4 x y z ∧ (x = y → y = z → a = b ∧ b = c) := by
  unfold K
  decide +kernel

variable {ι : Type} {d : ℕ}

def lift (w : ι → Fin d → Fin 4) (e : Fin 2 × Fin d ≃ Fin (2*d))
    (x : ι × (Fin d → Fin 2)) (i : Fin (2*d)) :=
  plane (w x.1 (e.symm i).2) (x.2 (e.symm i).2) (e.symm i).1

theorem code {w : ι → Fin d → Fin 4} (hw : IsCode (K 4) w)
    (e : Fin 2 × Fin d ≃ Fin (2*d)) : IsCode (K 3) (lift w e) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ ⟨z,c⟩ h
  have u (j : Fin d) := projects (w x j) (w y j) (w z j) (a j) (b j) (c j) fun i => by
    simpa only [lift,Equiv.symm_apply_apply] using h (e (i,j))
  obtain ⟨rfl,rfl⟩ := hw x y z fun j => (u j).1
  exact ⟨congrArg (Prod.mk _) (funext fun j => ((u j).2 rfl rfl).1),
    congrArg (Prod.mk _) (funext fun j => ((u j).2 rfl rfl).2)⟩

end Projective

theorem projective : 2 * k 4 ≤ k 3 ^ 2 := by
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  apply capacity_le (by positivity)
  intro d hd ι f w hw
  let e : Fin 2 × Fin d ≃ Fin (2*d) := Fintype.equivFinOfCardEq (by simp)
  have h := (Projective.code hw e).card_le_capacity_pow diag (show 0 < 2*d by omega)
  rw [div_pow,le_div_iff₀ (by positivity),← pow_mul]
  simpa [k] using h

end Shannon.Complete
