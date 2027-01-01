module

public import Shannon.Global

@[expose] public section

/-!
# The ordered binary alphabet

Write s(x) for the value of S₂ with weights (x,1). Scaling by
the second weight gives S(a,b) = b s(a/b) for a ≥ 0 and b > 0.
For the sunflower target, s(1) is the capacity of S₂.
-/

noncomputable section

namespace Shannon.Binary
open Tensor
open scoped NNReal

/-- The second weight one guarantees a nonzero graph, even at the origin. -/
def sun (x : ℝ) : Graph :=
  ⟨Weighted.sun x.toNNReal 1, (1 : Fin 2), by simp [Weighted.sun]⟩

def atom (a : ℝ) (ha : 0 < a) : Graph :=
  ⟨Weighted.atom a.toNNReal, (), Real.toNNReal_pos.mpr ha⟩

def scaled (a : ℝ) (ha : 0 < a) (x : ℝ) : Graph :=
  ⟨(atom a ha).val.prod (sun x).val, ((), (1 : Fin 2)), by
    simp [atom, sun, Weighted.prod, Weighted.atom, Weighted.sun, Real.toNNReal_pos, ha]⟩

def union (g k : Graph) : Graph :=
  ⟨g.val.pair false k.val, by
    obtain ⟨i, hi⟩ := g.property
    exact ⟨Sum.inl i, hi⟩⟩

variable {T : Graph} (V : Global T)

/-- The actual price section, extended to negative arguments by its value at zero. -/
def s (x : ℝ) : ℝ := V.val (sun x)

lemma atom_price (a : ℝ) (ha : 0 < a) : V.val (atom a ha) = a := by
  apply le_antisymm
  · refine (V.bounds _).2.trans ?_
    change (∑ _ : Unit, (a.toNNReal : ℝ)) ≤ a
    simp [Real.coe_toNNReal _ ha.le]
  · simpa [atom, Weighted.atom, Real.coe_toNNReal _ ha.le] using V.singleton (atom a ha) ()

lemma scale_price (a : ℝ) (ha : 0 < a) (x : ℝ) :
    V.val (scaled a ha x) = a * s V x := by
  rw [V.multiply (atom a ha) (sun x) _ rfl, atom_price]
  rfl

lemma union_price (g k : Graph) : V.val (union g k) = V.val g + V.val k :=
  V.additive g k _ rfl

/-- A disjoint union of two singleton graphs, one possibly of zero mass. -/
def two (u v : ℝ≥0) : Weighted :=
  (Weighted.atom u).pair false (Weighted.atom v)

private lemma two_code (u v : ℝ≥0) :
    IsCode (two u v).H (fun (i : Unit ⊕ Unit) (_ : Fin 1) ↦ i) := by
  intro i j k h
  have he := h 0
  cases i <;> cases j <;> cases k <;>
    simp [two, Weighted.atom, Weighted.pair] at he ⊢

lemma two_bound (u v : ℝ≥0) (h : ∃ i, 0 < (two u v).mass i) :
    (u : ℝ) + v ≤ V.val ⟨two u v, h⟩ := by
  have hb := V.code_bound ⟨two u v, h⟩ (by decide : 0 < 1) _ (two_code u v)
  simpa [Fintype.sum_sum_type, two, Weighted.pair, Weighted.atom] using hb

private lemma unit_masses : ∀ i, (sun 1).val.mass i = 1 := by
  intro i
  simp [sun, Weighted.sun]

theorem exact_sunflower (W : Global (sun 1)) : s W 1 = capacity S2 :=
  W.exact_unweighted unit_masses

/-- A binary alphabet with arbitrary nonnegative first weight and
strictly positive second weight. -/
def weighted (a b : ℝ) (hb : 0 < b) : Graph :=
  ⟨Weighted.sun a.toNNReal b.toNNReal, (1 : Fin 2), Real.toNNReal_pos.mpr hb⟩

/-- The second weight zero is interpreted by deletion of that letter. -/
def S (a b : ℝ) : ℝ :=
  if hb : 0 < b then V.val (weighted a b hb) else a

@[simp] theorem section_one (a : ℝ) : S V a 1 = s V a := by
  rw [S, dite_eq_left zero_lt_one, s]
  congr 1
  exact Subtype.ext (by simp [weighted, sun])

/-- This relates the two-variable price to any copy of the same graph,
independently of the choice of a positive vertex in its definition. -/
theorem value {g : Graph} {a b : ℝ} (hb : 0 < b)
    (hg : g.val = Weighted.sun a.toNNReal b.toNNReal) : V.val g = S V a b := by
  rw [S, dite_eq_left hb]
  exact congrArg V.val (Subtype.ext hg)

private lemma scale_mass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (i : Fin 2) :
    (scaled b hb (a / b)).val.mass ((), i) = (weighted a b hb).val.mass i := by
  by_cases hi : i = 0
  · apply NNReal.eq
    simp [hi, scaled, atom, sun, weighted, Weighted.prod, Weighted.atom, Weighted.sun,
      Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb.le,
      Real.coe_toNNReal _ (div_nonneg ha hb.le), mul_div_cancel₀ _ hb.ne']
  · simp [hi, scaled, atom, sun, weighted, Weighted.prod, Weighted.atom, Weighted.sun]

theorem homogeneity {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    S V a b = b * S V (a / b) 1 := by
  rw [section_one, ← scale_price V b hb, S, dite_eq_left hb]
  apply le_antisymm
  · exact V.transport _ _
      ⟨fun i ↦ ((), i), fun _ _ _ h ↦ h.2, scale_mass ha hb⟩
  · exact V.transport _ _
      ⟨fun i ↦ i.2, fun _ _ _ h ↦ ⟨trivial, h⟩, fun i ↦ (scale_mass ha hb i.2).symm⟩

end Shannon.Binary
