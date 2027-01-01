module

public import Capflower.Cube

@[expose] public section

/-!
# Comparisons between the three capacities

The parabola is read in two capset coordinates. The four translates of a
single exceptional position are read in four capflower coordinates. Both
constructions use the same block lemma.
-/

noncomputable section
namespace Shannon.Capflower
open Tensor Target Signed
local notation "Θ" => capacity

private def parabola : Weighted.Reading (blocks 3).val (product cap cap).val where
  word := fun ⟨a,x⟩ => (x, a + x^2)
  projects := by
    change ∀ i j k : Fin 3 × Fin 3, _
    simp only [Prod.forall, Signed.product, Weighted.prod, blocks, Block, cap, ternary,
      Model.graph, CF, C3]
    decide +kernel
  weights := fun _ => by
    change cap.val.mass _ * cap.val.mass _ = 1
    simp [cap_mass]

/-- A translate of the four permutations of 0111. -/
private def shift (a : Fin 3) (i : Fin 4) : Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  let f := fun j : Fin 4 => if i = j then a else a + 1
  (f 0, f 1, f 2, f 3)

private def fourth : Weighted.Reading (blocks 4).val
    (product cf (product cf (product cf cf))).val where
  word := Function.uncurry shift
  projects := by
    change ∀ i j k : Fin 3 × Fin 4, _
    simp only [Prod.forall, Signed.product, Weighted.prod, blocks, Block, cf, CF, Function.uncurry]
    decide +kernel
  weights := fun _ => by
    change (1 : NNReal) * (1 * (1 * 1)) = 1
    simp

private def reflection : Weighted.Reading cap.val (product cf cf).val where
  word := fun (i : Fin 3) => (i, -i)
  projects := by
    change ∀ i j k : Fin 3, CF i j k ∧ CF (-i) (-j) (-k) → C3 i j k
    unfold CF C3
    decide
  weights := fun i => by
    change (1 : NNReal) * 1 = cap.val.mass i
    simp [cap_mass]

variable {T : Graph} (V : Global T)

theorem lift : 3 * V.val cf ≤ V.val cap ^ 2 := by
  have h := (blocks_le V 3).trans (V.transport _ _ parabola)
  rw [V.multiply cap cap (product cap cap) rfl] at h
  simpa [pow_two] using h

theorem four : 4 ≤ V.val cf ^ 3 := by
  have h := (blocks_le V 4).trans (V.transport _ _ fourth)
  rw [V.multiply cf (product cf (product cf cf)) (product cf (product cf (product cf cf))) rfl,
    V.multiply cf (product cf cf) (product cf (product cf cf)) rfl,
    V.multiply cf cf (product cf cf) rfl] at h
  apply le_of_mul_le_mul_right _ (V.pos cf)
  push_cast at h
  linarith only [h]

theorem reflected : V.val cap ≤ V.val cf ^ 2 := by
  have h := V.transport _ _ reflection
  rwa [V.multiply cf cf (product cf cf) rfl, ← pow_two] at h

theorem restriction : S V 1 1 ≤ V.val cf := by
  rw [S,ordered.eq V ⟨0,zero_lt_one⟩]
  refine V.transport _ _ ⟨fun i => Fin.castSucc (i : Fin 2), ?_, ?_⟩
  · change ∀ i j k : Fin 2, CF i.castSucc j.castSucc k.castSucc → S2 i j k
    unfold CF S2
    decide
  · change ∀ i : Fin 2, 1 = (![1,1] i : ℝ).toNNReal
    intro i
    fin_cases i <;> simp

/-- Fill the second weight up to the first. The missing mass costs at most
its face value, by subadditivity and the total mass bound. -/
lemma fill {a b : ℝ} (hb : 0 ≤ b) (h : b ≤ a) :
    a * S V 1 1 ≤ S V a b + (a - b) := by
  have ha := hb.trans h
  have hu : ∀ i : Fin 2, 0 ≤ ![a,b] i := by intro i; fin_cases i <;> assumption
  have hv : ∀ i : Fin 2, 0 ≤ ![0,a-b] i := by
    intro i
    fin_cases i
    · exact le_rfl
    · exact sub_nonneg.mpr h
  rw [S, ← ordered.scale V _ ha]
  refine (ordered.combine V hu hv ?_).trans (add_le_add_right ((ordered.upper V hv).trans ?_) _)
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_two]

lemma cap_le_twice : V.val cap ≤ 2 * V.val cf := by
  by_contra! h
  have H := pow_le_pow_left₀ (V.pos cf).le (show V.val cf ≤ 3/2 by linarith [cap_upper V]) 3
  linarith [four V]

theorem cubic : V.val cap + 2 * V.val cf * (S V 1 1 - 1) ≤ V.val cf ^ 3 := by
  have h := fill V (V.pos cap).le (cap_le_twice V)
  linarith only [h, cube V]

end Shannon.Capflower
