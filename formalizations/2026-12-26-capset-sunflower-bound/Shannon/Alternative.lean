module

public import Shannon.SeedBound

@[expose] public section

/-!
# Starting the four-role arm

Use role 1 and the shifted role 3 on the doubled side, and role 2
and the shifted center on the other. Marking the position removes
the shifted center from this arm. On the empty set only roles 1 and
2 are present. All three inequalities use the same four-cell check.
-/

noncomputable section
namespace Shannon.Schedule
open Tensor (Graph Global)
open Seeds (Entry compatible row)

private def cells := merge true (row [] [1,3]) (row [] [0,2])

private def role (i : ℕ) := Fin.ofNat 4 i
private def shift (i : ℕ) := i = 0 ∨ i = 3
private instance (i) : Decidable (shift i) := by unfold shift; infer_instance
private def bitAt (i : ℕ) : Fin 2 := if shift i then 0 else 1
private def cell (k i : ℕ) : Base.Raw (Fin 4) := (role i, if shift i then {k} else ∅)

private lemma test : ∀ x ∈ cells, ∀ y ∈ cells, ∀ z ∈ cells,
    Seeds.H (role x.1) (role y.1) (role z.1) →
    S2 (bitAt x.1) (bitAt y.1) (bitAt z.1) → compatible x y z := by
  unfold Seeds.H S2 compatible
  decide +kernel

variable {T : Graph} (V : Global T) (v : ℕ → ℝ)
    {a e d : ℝ} (hv : ∀ j, 0 < v j) (ha : 0 < a) (he : 0 < e) (hd : 0 < d) (k : ℕ)

private def mass (v : ℕ → ℝ) (a e d : ℝ) (k i : ℕ) :=
  ((marked a e d).host v).w (cell k i)

private lemma attach {l : List Entry} {r : ℝ} {J : Finset ℕ} {m : Option ℕ}
    (A : priced V (mass v a e d k) l r)
    (sub : ∀ x ∈ l, x ∈ cells)
    (mem : ∀ i ∈ l.map Prod.fst, (marked a e d).atLabel J m 1 (cell k i)) :
    (marked a e d).Arm v V J m 1 r := by
  refine Region.Has.embed A (fun x => cell k x.1)
    (fun _ hx => mem _ (List.mem_map_of_mem hx)) ?_ (fun _ _ => rfl)
  intro x y z hx hy hz h
  apply test _ (sub x hx) _ (sub y hy) _ (sub z hz) h.1
  have eq (i) : Orders.digit k ((marked a e d).cell (cell k i)) = bitAt i := by
    by_cases hi : shift i <;> simp [Orders.digit,Base.cell,cell,bitAt,hi]
  simpa only [eq] using h.2 k

include hv ha he hd in
theorem shell_start :
    (marked a e d).Arm v V ∅ none 1 (Binary.S V e d) ∧
    (marked a e d).Arm v V {k} none 1 (Binary.S V (e + v k*d) (v k*a + d)) ∧
    (marked a e d).Arm v V {k} (some k) 1 (Binary.S V (e + v k*d) d) := by
  have pos (i) : 0 < mass v a e d k i := by
    apply mul_pos (Finset.prod_pos fun j _ => hv j)
    change 0 < ![a,e,d,d] (role i)
    generalize role i = j
    fin_cases j <;> assumption
  have one := price_row V [1] pos (by decide) (by decide)
  have two := price_row V [2] pos (by decide) (by decide)
  have left := price_row V [1,3] pos (by decide) (by decide)
  have right := price_row V [0,2] pos (by decide) (by decide)
  have a₀ : mass v a e d k 0 = v k*a := by simp [mass,Base.host,cell,shift,-mul_eq_mul_left_iff]; rfl
  have a₁ : mass v a e d k 1 = e := by simp [mass,Base.host,cell,shift]; rfl
  have a₂ : mass v a e d k 2 = d := by simp [mass,Base.host,cell,shift]; rfl
  have a₃ : mass v a e d k 3 = v k*d := by simp [mass,Base.host,cell,shift,-mul_eq_mul_left_iff]; rfl
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,a₀,a₁,a₂,a₃]
    at one two left right
  refine ⟨attach V v k (one.sun two) (by decide +kernel) ?_,
    attach V v k (left.sun right) (by decide +kernel) ?_,
    attach V v k (left.sun two) (by decide +kernel) ?_⟩
  all_goals
    intro i hi
    simp [merge,Seeds.row,Seeds.prepend] at hi
    rcases hi with (rfl|rfl|rfl|rfl)
    all_goals simp [Base.atLabel,Base.inSet,cell,shift,role,Orders.label,Orders.moved,
      Orders.ordinary,Base.cell,marked,Orders.advance,Fin.ofNat]

end Shannon.Schedule
