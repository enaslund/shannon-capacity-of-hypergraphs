module

public import Shannon.SeedBound

@[expose] public section

/-!
# A signed quotient of six binary positions

Store each word by its mask of ones. In terms of zeros, the empty
mask is the center. The first arm consists of six four-sets and nine
pairs crossing the partition 3 + 3. The second arm is the four-role
shell on the singletons, the full set and two triple designs.
-/

noncomputable section
namespace Shannon.Flower
open Tensor Target Schedule

private def layers : Fin 7 → List ℕ :=
  ![[63],[3,5,6,24,40,48],[54,53,51,46,45,43,30,29,27],
    [62,61,59,55,47,31],[0],Seeds.third,Seeds.third.map (63 ^^^ ·)]

private def leaf (i : Fin 7) := Seeds.row [] (layers i)
private def paths : Fin 4 → List Seeds.Entry := ![leaf 3,leaf 4,leaf 5,leaf 6]

private def right :=
  (List.finRange 4).flatMap fun i => (paths i).map (Seeds.prepend (.shell i))

private def left := merge true (leaf 1) (leaf 2)

set_option maxHeartbeats 5500000 in
private theorem checked : Seeds.Projects 6 (triple (leaf 0) left right) :=
  project_triple (by decide +kernel) (Seeds.check_sound (by decide +kernel) (by decide +kernel))
    (Seeds.check_sound (by decide +kernel) (by decide +kernel))
    (Seeds.check_sound (by decide +kernel) (by decide +kernel))

theorem shell_bound {T : Graph} (V : Global T) :
    A V 1 (S V 6 9) (shellCost V 6 1 10) ≤ Binary.s V 1 ^ 6 := by
  let w := cubeWeight 6 (fun _ => 1)
  have valid : ∀ i, layers i ≠ [] ∧ (layers i).Nodup := by decide +kernel
  have site (i : Fin 7) : priced V w (leaf i) (layers i).length := by
    have h := price_row V (layers i) (cube_pos 6 (fun _ => 1) (fun _ => zero_lt_one))
      (valid i).1 (valid i).2
    have e : cubeWeight 6 (fun _ => 1) = fun _ => 1 := by funext i; simp [cubeWeight]
    simpa [leaf,w,e] using h
  have p (i : Fin 7) : priced V w (leaf i) (![1,6,9,6,1,10,10] i) := by
    have e : ∀ j, (layers j).length = (![1,6,9,6,1,10,10] : Fin 7 → ℕ) j := by decide +kernel
    have h := site i
    rw [e] at h
    fin_cases i <;> norm_num at h ⊢ <;> exact h
  have r : priced V w right (shellCost V 6 1 10) := by
    refine priced.node shell .shell (fun h => Seeds.four_roles h) paths _ ![6,1,10,10] ?_ ?_
    · intro i e he
      exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map_of_mem he⟩
    · intro i
      fin_cases i
      · exact p 3
      · exact p 4
      · exact p 5
      · exact p 6
  have h := ((p 0).triple ((p 1).ordered (p 2)) r).cube (fun _ => zero_lt_one) checked
  simpa using h

end Shannon.Flower
