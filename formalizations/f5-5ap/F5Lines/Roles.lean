module

public import F5Lines.Letters

/-!
# Four roles and finite projections

In order the roles are A₊, A₋, E, I. In a mixed reading either one or
three positions are in E ∪ I. In the latter case they are all in I, or
all in E with opposite signs at the two remaining positions.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines
open Box Finset
variable {G Q : Box}

namespace Price
variable (V : Price)

/-- Apply substitution to a subset of a box using a label function. -/
theorem split (G Q : Box) (p : G.A → Prop) (l : G.A → Q.A) (u : Q.A → ℝ)
    (proj : ∀ x, G.rel x → (∀ i, p (x i)) → Q.rel (l ∘ x))
    (prices : ∀ j, u j ≤ V.v (G.sub fun i => p i ∧ l i = j)) :
    V.v (Q.weigh u) ≤ V.v (G.sub p) := by
  let X (j : Q.A) := G.sub fun i => p i ∧ l i = j
  refine V.quotient (X := X) ⟨fun j => ⟨fun i => ⟨i.val, i.property.1⟩,
    fun _ => id, fun _ => le_rfl⟩, ?_⟩ (fun j => max_le (prices j) (V.nn _))
  intro x y hy
  have hh := proj (fun t => (y t).val) hy (fun t => (y t).property.1)
  rwa [show l ∘ (fun t => (y t).val) = x from funext fun t => (y t).property.2] at hh

theorem part (G : Box) (p : G.A → Prop) [DecidablePred p]
    (h : ∀ x, G.rel x → (∀ i, p (x i)) → Flat x) :
    (∑ i, if p i then G.wt i else 0) ≤ V.v (G.sub p) := by
  let H := G.sub p
  have he : H.Indep id := fun x hx i j =>
    Subtype.ext (h _ hx (fun t => (x t).property) i j)
  apply le_trans _ (V.code he)
  rw [← sum_filter, sum_subtype (F := H.fin) _ (by simp)]
  exact le_rfl

end Price

namespace Table
abbrev Row := Fin 5

def count (x : Row → D) (j : D) := ∑ i, if x i = j then 1 else 0

abbrev mixed (x : Row → D) :=
  count x 2 + count x 3 = 1 ∨
  count x 3 = 3 ∧ count x 2 = 0 ∨
  count x 2 = 3 ∧ count x 3 = 0 ∧ count x 0 = 1

abbrev roles (x : Row → D) := Flat x ∨ mixed x
abbrev signed := plain roles (fun _ => .inl fun _ _ => rfl)

def w (a b c f : ℝ) : D → ℝ := ![a, b, c, f]
abbrev block (a b c f : ℝ) := signed.weigh (w a b c f)

theorem pure {x} (h : mixed x) : ¬Flat x := by
  intro e
  rw [flat_iff.mp e] at h
  have hn : ∀ d, ¬mixed (fun _ => d) := by decide +kernel
  exact hn _ h

variable {n : ℕ} {α : Type} {β : Type}

/-- It suffices to test weakly increasing tuples, including repetitions. -/
def multisets (p : (Row → Fin n) → Bool) : Bool :=
  let v := List.finRange n
  v.all fun a => (v.drop a.val).all fun b => (v.drop b.val).all fun c =>
    (v.drop c.val).all fun d => (v.drop d.val).all fun e => p ![a, b, c, d, e]

theorem test {p : (Row → Fin n) → Bool} (hp : multisets p = true)
    (x : Row → Fin n) : p (x ∘ Tuple.sort x) := by
  have mem {i j : Fin n} (e : i ≤ j) : j ∈ (List.finRange n).drop i.val := by
    apply List.mem_drop_iff_getElem.mpr
    refine ⟨j.val - i.val, by simp; omega, ?_⟩
    rw [List.getElem_finRange]
    exact Fin.ext (Nat.add_sub_of_le e)
  let y := x ∘ Tuple.sort x
  have mono : Monotone y := Tuple.monotone_sort x
  simp only [multisets, List.all_eq_true] at hp
  have h := hp _ (List.mem_finRange (y 0)) _ (mem (mono (show 0 ≤ (1:Row) by decide)))
    _ (mem (mono (show 1 ≤ (2:Row) by decide))) _ (mem (mono (show 2 ≤ (3:Row) by decide)))
    _ (mem (mono (show 3 ≤ (4:Row) by decide)))
  rw [eta5] at h
  exact h

variable (x : Row → α) (σ : Equiv.Perm Row)

theorem flat_perm (f : α → β) : Flat (f ∘ x ∘ σ) ↔ Flat (f ∘ x) := by
  constructor
  · intro e i j
    simpa using e (σ.symm i) (σ.symm j)
  · exact fun e i j => e _ _

theorem flat_sort : Flat (x ∘ σ) ↔ Flat x := flat_perm x σ id

theorem z_perm (f : α → F) : Z (f ∘ x ∘ σ) ↔ Z (f ∘ x) := by
  unfold Z
  exact iff_of_eq (congrArg (· = 0) (Equiv.sum_comp σ (f ∘ x)))

theorem mixed_perm (f : α → D) : mixed (f ∘ x ∘ σ) ↔ mixed (f ∘ x) := by
  have e (j) : count (f ∘ x ∘ σ) j = count (f ∘ x) j :=
    Equiv.sum_comp σ fun i => if f (x i) = j then (1:ℕ) else 0
  simp only [mixed, e]

def zero (x : Row → F) : Bool :=
  ((x 0).val + (x 1).val + (x 2).val + (x 3).val + (x 4).val) % 5 == 0

theorem zero_iff (x : Row → F) : zero x = true ↔ Z x := by
  have he : ((↑((x 0).val + (x 1).val + (x 2).val + (x 3).val + (x 4).val) : F)) =
      ∑ t, x t := by simp [Fin.sum_univ_five]
  rw [zero, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, he]
  rfl

def same [DecidableEq α] (x : Row → α) : Bool :=
  x 0 == x 1 && x 0 == x 2 && x 0 == x 3 && x 0 == x 4

theorem same_iff [DecidableEq α] : same x = true ↔ Flat x := by
  simp only [same, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, fun e => ⟨⟨⟨e _ _, e _ _⟩, e _ _⟩, e _ _⟩⟩
  rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
  apply flat_iff.mpr
  funext i
  fin_cases i <;> first | rfl | exact a.symm | exact b.symm | exact c.symm | exact d.symm

def tally (f : Row → ℕ) := f 0 + f 1 + f 2 + f 3 + f 4

def mixedB (x : Row → D) : Bool :=
  let c (j : D) := tally fun t => if x t = j then 1 else 0
  c 2 + c 3 == 1 || c 3 == 3 && c 2 == 0 || c 2 == 3 && c 3 == 0 && c 0 == 1

theorem mixed_iff (y : Row → D) : mixedB y = true ↔ mixed y := by
  simp only [mixedB, mixed, tally, count, Fin.sum_univ_five, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, or_assoc, and_assoc]

end Table
end Shannon.Lines
