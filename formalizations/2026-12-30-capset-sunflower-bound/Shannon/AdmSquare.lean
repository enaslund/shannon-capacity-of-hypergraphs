module

public import Shannon.AdmBase

@[expose] public section

/-!
# A signed square

The eight selected cells of two signed factors yield a second recursion. Its two
non-central branches can be used with different input weights.
-/

noncomputable section

namespace Shannon.Adm

open Tensor
open scoped NNReal

namespace Square
open Weighted

abbrev Cells := Unit ⊕ ((Unit ⊕ Unit) ⊕ Unit ⊕ Unit) ⊕ (Unit ⊕ Unit ⊕ Unit)

def cell : Cells → Fin 3 × Fin 3
  | .inl _ => (0,0)
  | .inr (.inl (.inl (.inl _))) => (0,2)
  | .inr (.inl (.inl (.inr _))) => (2,0)
  | .inr (.inl (.inr (.inl _))) => (2,1)
  | .inr (.inl (.inr (.inr _))) => (1,2)
  | .inr (.inr (.inl _)) => (2,2)
  | .inr (.inr (.inr (.inl _))) => (0,1)
  | .inr (.inr (.inr (.inr _))) => (1,0)

def tree (u v a b c : ℝ≥0) : Weighted :=
  triple (atom a)
    (triple (pair false (atom b) (atom (v*a))) (atom (v*c)) (atom (u*b)))
    (pair true (atom (v*b)) (pair false (atom c) (atom (u*a))))

private theorem cases8 (P : Cells → Prop)
    (h0 : P (.inl ()))
    (h1 : P (.inr (.inl (.inl (.inl ())))))
    (h2 : P (.inr (.inl (.inl (.inr ())))))
    (h3 : P (.inr (.inl (.inr (.inl ())))))
    (h4 : P (.inr (.inl (.inr (.inr ())))))
    (h5 : P (.inr (.inr (.inl ()))))
    (h6 : P (.inr (.inr (.inr (.inl ())))))
    (h7 : P (.inr (.inr (.inr (.inr ()))))) : ∀ x, P x := by
  rintro (_ | (((_ | _) | (_ | _)) | (_ | (_ | _)))) <;> assumption

set_option maxHeartbeats 4000000 in
theorem projection (u v a b c : ℝ≥0) :
    ∀ x y z : Cells, (prod (signed 1 u v) (signed a c b)).H (cell x) (cell y) (cell z) →
      (tree u v a b c).H x y z := by
  apply cases8 <;> apply cases8 <;> apply cases8 <;>
    simp [tree, triple, pair, atom, prod, signed, cell, Ak]

def reading (u v a b c : ℝ≥0) :
    Reading (tree u v a b c) (prod (signed 1 u v) (signed a c b)) where
  word := cell
  projects := projection u v a b c
  weights := by
    change ∀ x : Cells, _
    apply cases8 <;> simp [tree, triple, pair, atom, prod, signed, cell]

end Square

open Signed
variable (V : Global adm)

private theorem raw (u v a b c : ℝ≥0)
    (hu : 0 < u) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    V.val (signed a
      (V.val (signed (b+v*a) (v*c) (u*b) (by positivity))).toNNReal
      (V.val (sun (v*b) (c+u*a) (by positivity))).toNNReal ha)
      ≤ V.val (signed 1 u v zero_lt_one) * V.val (signed a c b ha) := by
  let X := atom a ha
  let Y₀ := pair false (atom b hb) (atom (v*a) (mul_pos hv ha))
  let Y := triple Y₀ (atom (v*c) (mul_pos hv hc)) (atom (u*b) (mul_pos hu hb))
  let Z₁ := pair false (atom c hc) (atom (u*a) (mul_pos hu ha))
  let Z := pair true (atom (v*b) (mul_pos hv hb)) Z₁
  rw [← V.multiply _ _ (product (signed 1 u v zero_lt_one) (signed a c b ha)) rfl]
  refine le_trans ?_ (V.transport (triple X Y Z) _ (Square.reading u v a b c))
  apply V.signed_triple (V.atom_value a ha).ge
  · rw [Real.coe_toNNReal _ (V.pos _).le]
    apply V.signed_triple _ (V.atom_value _ _).ge (V.atom_value _ _).ge
    rw [V.additive _ _ Y₀ rfl, V.atom_value, V.atom_value, NNReal.coe_add]
  · rw [Real.coe_toNNReal _ (V.pos _).le]
    apply V.sun_pair (V.atom_value _ _).ge
    rw [V.additive _ _ Z₁ rfl, V.atom_value, V.atom_value, NNReal.coe_add]

theorem square (u v a b c : ℝ)
    (hu : 0 < u) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    A V a (A V (b+v*a) (u*b) (v*c)) (S V (v*b) (c+u*a)) ≤
      A V 1 u v * A V a b c := by
  rw [A_swap V a b c, A_swap V (b+v*a) (u*b) (v*c)]
  have h := raw V u.toNNReal v.toNNReal a.toNNReal b.toNNReal c.toNNReal
    (Real.toNNReal_pos.mpr hu) (Real.toNNReal_pos.mpr hv)
    (Real.toNNReal_pos.mpr ha) (Real.toNNReal_pos.mpr hb) (Real.toNNReal_pos.mpr hc)
  have right := Binary.value V (a := v*b) (b := c+u*a) (by positivity)
    (g := sun (v.toNNReal*b.toNNReal) (c.toNNReal+u.toNNReal*a.toNNReal)
      (mul_pos (Real.toNNReal_pos.mpr hv) (Real.toNNReal_pos.mpr hb)))
    (by rw [Real.toNNReal_add hc.le (mul_pos hu ha).le, Real.toNNReal_mul hu.le,
         Real.toNNReal_mul hv.le]; rfl)
  rw [A_eq V ha,A_eq V ha,A_eq V zero_lt_one,A_eq V (show 0 < b+v*a by positivity),
    ordered_value V _ _ (by positivity), ← right]
  simpa only [Real.toNNReal_one,
    Real.toNNReal_add hb.le (mul_pos hv ha).le, Real.toNNReal_mul hu.le,
    Real.toNNReal_mul hv.le] using h

end Shannon.Adm
