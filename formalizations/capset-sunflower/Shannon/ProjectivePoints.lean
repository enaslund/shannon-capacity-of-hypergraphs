module

public import Shannon.ActiveSplit

@[expose] public section

/-!
# Counting fibers in a finite binary projection

We use the unit-weight value of a set of labels. Dropping coordinates
multiplies this value by at least the common number of independent
lifts. For binary points a hyperplane gives an ordered split.
-/

noncomputable section
namespace Shannon.Layer.Active.Projective
open Tensor Target Flags
open scoped Classical

variable {T : Graph} (V : Global T) {α β : Type}

def value (G : Model α) (s : Finset α) := cost V G (fun _ => 1) s

lemma count (G : Model α) (s : Finset α) {δ : Type} [Fintype δ] (f : δ → α)
    (hf : Function.Injective f) (hs : ∀ i, f i ∈ s)
    (h : ∀ i j k, i ∈ s → j ∈ s → k ∈ s → G.H i j k → i = j ∧ j = k) :
    (Fintype.card δ : ℝ) ≤ value V G s := by
  let e : δ → s := fun i => ⟨f i, hs i⟩
  have hinj : Function.Injective e := fun _ _ t => hf (congrArg Subtype.val t)
  have p := free V (block G s) (fun _ => 1) (fun _ => zero_le_one)
    (fun i j k h' =>
      let u := h _ _ _ i.property j.property k.property h'
      ⟨Subtype.ext u.1, Subtype.ext u.2⟩)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at p
  exact le_trans (Nat.cast_le.mpr (Fintype.card_le_of_injective e hinj)) p

lemma lift (G : Model α) (H : Model β) (s : Finset α) (t : Finset β)
    (f : α → β) {δ : Type} [Fintype δ] (e : β → δ → α)
    (inj : ∀ i ∈ t, Function.Injective (e i))
    (mem : ∀ i ∈ t, ∀ a, e i a ∈ s ∧ f (e i a) = i)
    (h : ∀ i j k, i ∈ s → j ∈ s → k ∈ s → G.H i j k → H.H (f i) (f j) (f k))
    (h' : ∀ i j k, i ∈ s → j ∈ s → k ∈ s → G.H i j k →
      f i = f j → f j = f k → i = j ∧ j = k) :
    (Fintype.card δ : ℝ) * value V H t ≤ value V G s := by
  let a (u : t) := s.filter (fun i => f i = u.val)
  unfold value cost
  rw [← Model.scale _ _ _ (Nat.cast_nonneg _)]
  apply quotient V G (fun _ => 1) (block H t) s a _ (fun _ => zero_le_one)
  · exact fun _ => Finset.filter_subset _ _
  · intro u v w i j k hi hj hk g
    obtain ⟨hi, ei⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, ej⟩ := Finset.mem_filter.mp hj
    obtain ⟨hk, ek⟩ := Finset.mem_filter.mp hk
    have r := h i j k hi hj hk g
    rwa [ei, ej, ek] at r
  · intro u
    rw [mul_one]
    apply count V G _ (e u) (inj u u.property) (fun i => Finset.mem_filter.mpr (mem u u.property i))
    intro i j k hi hj hk g
    obtain ⟨hi, ei⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, ej⟩ := Finset.mem_filter.mp hj
    obtain ⟨hk, ek⟩ := Finset.mem_filter.mp hk
    exact h' _ _ _ hi hj hk g (ei.trans ej.symm) (ej.trans ek.symm)

variable (E : Type) [AddCommGroup E] [Module F E] [Fintype E]

def point : Model E := ⟨fun x y z => (x = y ∧ y = z) ∨ x + y + z = 0, fun _ => .inl ⟨rfl, rfl⟩⟩

def nz := Finset.univ.filter fun x : E => x ≠ 0

def points := value V (point E) (nz E)

omit [Module F E] in
@[simp] lemma in_nz {x : E} : x ∈ nz E ↔ x ≠ 0 := by simp [nz]

omit [Module F E] in
lemma point_step : S V (Fintype.card E) (points V E) ≤ points V (F × E) := by
  let t (i : Fin 2) := (nz (F × E)).filter (fun x => if i = 0 then x.1 = 1 else x.1 = 0)
  apply quotient V (point (F × E)) (fun _ => 1) ordered _ t _ (fun _ => zero_le_one)
  · exact fun i => Finset.filter_subset _ _
  · intro i j k x y z hx hy hz e
    have a := (Finset.mem_filter.mp hx).2
    have b := (Finset.mem_filter.mp hy).2
    have c := (Finset.mem_filter.mp hz).2
    have f : (x.1 = y.1 ∧ y.1 = z.1) ∨ x.1 + y.1 + z.1 = 0 := by
      rcases e with ⟨rfl, rfl⟩|e
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (congrArg Prod.fst e)
    revert f
    fin_cases i <;> fin_cases j <;> fin_cases k <;> intro f <;>
      simp_all [ordered, S2]
  · intro i
    fin_cases i
    · apply count V _ _ (fun x : E => ((1 : F), x)) (fun _ _ e => congrArg Prod.snd e)
      · intro i
        simp [t]
      intro x y z hx hy hz e
      rcases e with d|e
      · exact d
      have d : x.1 + y.1 + z.1 = 0 := congrArg Prod.fst e
      simp [t] at hx hy hz
      rw [hx.2, hy.2, hz.2] at d
      exact (show (1 : F) + 1 + 1 ≠ 0 by decide) d |>.elim
    · have h := lift V (point (F × E)) (point E) (t 1) (nz E) Prod.snd
        (fun x (_ : Unit) => (0, x)) (fun _ _ => Function.injective_of_subsingleton _)
        (by intro x hx u; simp [t, (in_nz E).mp hx]) (by
          rintro i j k _ _ _ (⟨rfl, rfl⟩|e)
          · exact .inl ⟨rfl, rfl⟩
          exact .inr (congrArg Prod.snd e)) (by
          intro i j k hi hj hk _ a b
          simp [t] at hi hj hk
          exact ⟨Prod.ext (hi.2.trans hj.2.symm) a, Prod.ext (hj.2.trans hk.2.symm) b⟩)
      simpa [points, value] using h

end Shannon.Layer.Active.Projective
