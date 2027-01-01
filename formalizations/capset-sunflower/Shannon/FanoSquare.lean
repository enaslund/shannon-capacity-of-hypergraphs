module

public import Shannon.ProjectivePoints
public import Shannon.OrderedTransfer

@[expose] public section

/-!
# A square of the Fano plane

In dimension three, taking two copies before splitting gives a better bound
for the nonzero points. The two branches use 28 and 10 of the 49 cells.
The first splits as an ordered pair, the second as a ternary alphabet.
-/

noncomputable section
namespace Shannon.Layer.Active.Projective.Fano
open Tensor Target Flags

private abbrev B := F × F × F
private abbrev Cell := B × B
private def grid := times (point B) (point B)

/-- Identify 1 through 7 with the nonzero binary triples. -/
private def vec (n : ℕ) : B := (n, (n / 2 : ℕ), (n / 4 : ℕ))

private def cells (l : List (ℕ × ℕ)) := (l.map (Prod.map vec vec)).toFinset

private def first : Fin 2 → Finset Cell := ![
  cells [(1, 3), (1, 7), (2, 3), (2, 7), (3, 1), (3, 2), (3, 5), (3, 6),
    (5, 3), (5, 7), (6, 3), (6, 7), (7, 1), (7, 2), (7, 5), (7, 6)],
  cells [(1, 2), (1, 6), (2, 1), (2, 5), (3, 4), (4, 3), (4, 7), (5, 2),
    (5, 6), (6, 1), (6, 5), (7, 4)]]

private def last : Fin 3 → Finset Cell := ![
  cells [(1, 1), (1, 5), (2, 2), (2, 6)], cells [(5, 1), (5, 5), (6, 2), (6, 6)],
  cells [(4, 4), (7, 3)]]

private def left := first 0 ∪ first 1
private def right := last 0 ∪ last 1 ∪ last 2

private instance (x y z : Cell) : Decidable (grid.H x y z) := by
  unfold grid times point
  dsimp
  infer_instance

private lemma outer : ∀ i ∈ right, ∀ j ∈ right, ∀ k ∈ left, ¬ grid.H i j k := by decide +kernel
private lemma binary : ∀ i ∈ first 1, ∀ j ∈ first 1, ∀ k ∈ first 0, ¬ grid.H i j k :=
  by decide +kernel

private lemma third : ∀ a b c, ∀ i ∈ last a, ∀ j ∈ last b, ∀ k ∈ last c,
    grid.H i j k → a + b + c = 0 := by decide +kernel

private def Single (s : Finset Cell) :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, grid.H i j k → i = j ∧ j = k

private instance (s : Finset Cell) : Decidable (Single s) := by unfold Single; infer_instance

private lemma single : (∀ i, Single (first i)) ∧ (∀ i, Single (last i)) := by decide +kernel


variable (V : Global cap)

private lemma price {s : Finset Cell} (h : Single s) :
    value V grid s = s.card := by
  have e := free V (block grid s) (fun _ => 1) (fun _ => zero_le_one) fun i j k p =>
    let d := h i i.property j j.property k k.property p
    ⟨Subtype.ext d.1, Subtype.ext d.2⟩
  simpa [value, cost] using le_antisymm ((block grid s).upper V (fun _ => zero_le_one)) e

private lemma sym : Symm grid := by
  have p : Symm (point B) := by
    constructor <;> intro i j k h <;> rcases h with ⟨rfl, rfl⟩ | h
    · exact (point B).diag _
    · right; rwa [add_comm _ i, ← add_assoc]
    · exact (point B).diag _
    · right; rwa [add_comm j i]
  exact ⟨fun h => ⟨p.rot h.1, p.rot h.2⟩, fun h => ⟨p.swap h.1, p.swap h.2⟩⟩

private lemma left_price : S V 16 12 ≤ value V grid left := by
  have h := ordered_cost (G := grid) V (fun _ => zero_le_one)
    (s := left) Finset.subset_union_left Finset.subset_union_right sym (b := first 1) (a := first 0)
    (fun _ _ _ hi hj hk => binary _ hi _ hj _ hk)
  change S V (value V grid _) (value V grid _) ≤ _ at h
  rw [price V (single.1 0), price V (single.1 1), show (first 0).card = 16 by decide +kernel,
    show (first 1).card = 12 by decide +kernel] at h
  simpa [value] using h

private lemma right_price : K V 4 4 2 ≤ value V grid right := by
  refine quotient V grid (fun _ => 1) ternary _ last _ (fun _ => zero_le_one) ?_
    (fun _ _ _ _ _ _ hi hj hk => third _ _ _ _ hi _ hj _ hk) ?_
  · intro i; fin_cases i <;> simp [right] <;> grind
  intro i
  change _ ≤ value V grid (last i)
  rw [price V (single.2 i), show (last i).card = ![4, 4, 2] i from
    (show ∀ j, (last j).card = ![4, 4, 2] j by decide +kernel) i]
  fin_cases i <;> norm_num

private theorem square : S V (S V 16 12) (K V 4 4 2) ≤ points V B ^ 2 := by
  have mem : ∀ i ∈ left ∪ right, i.1 ≠ 0 ∧ i.2 ≠ 0 := by decide +kernel
  have sub : left ∪ right ⊆ nz B ×ˢ nz B := fun i hi => by
    simpa only [Finset.mem_product, in_nz] using mem i hi
  have h := ordered_cost (G := grid) V (fun _ => zero_le_one)
    (Finset.subset_union_left.trans sub) (Finset.subset_union_right.trans sub) sym
    (fun _ _ _ hi hj hk => outer _ hi _ hj _ hk)
  rw [points, value, sq, ← cost_times V _ _ (fun _ => zero_le_one) (fun _ => zero_le_one)]
  rw [show tensor (fun _ : B => (1 : ℝ)) (fun _ : B => 1) = fun _ =>
    1 from funext fun _ => one_mul 1]
  refine le_trans ?_ h
  apply ordered.mono V
  · intro i; fin_cases i
    · exact cost_nonneg V grid (fun _ => 1) left
    · exact cost_nonneg V grid (fun _ => 1) right
  intro i; fin_cases i
  · exact left_price V
  · exact right_price V

/-- A new starting value for the point recurrence in dimension three. -/
theorem bound {E : Type} [AddCommGroup E] [Module F E] [Fintype E]
    (h : Fintype.card E = 8) :
    Real.sqrt (S V (S V 16 12) (K V 4 4 2)) ≤ points V E := by
  have same : Module.finrank F E = Module.finrank F B := by
    apply Nat.pow_right_injective (a := Fintype.card F) (by decide)
    dsimp only
    rw [← Module.card_eq_pow_finrank, ← Module.card_eq_pow_finrank, h]
    decide
  let f := LinearEquiv.ofFinrankEq E B same
  have l := lift V (point E) (point B) (nz E) (nz B) f (fun i (_ : Unit) => f.symm i)
    (fun _ _ => Function.injective_of_subsingleton _)
    (fun i hi _ => by simp [(in_nz B).mp hi]) (by
      rintro i j k _ _ _ (⟨rfl, rfl⟩ | e)
      · exact (point B).diag _
      · right; rw [← map_add, ← map_add, e, map_zero])
    (fun _ _ _ _ _ _ _ u v => ⟨f.injective u, f.injective v⟩)
  have le : points V B ≤ points V E := by simpa [points] using l
  refine le_trans ?_ le
  exact Real.sqrt_le_iff.mpr ⟨cost_nonneg V (point B) (fun _ => 1) (nz B), square V⟩

end Shannon.Layer.Active.Projective.Fano
