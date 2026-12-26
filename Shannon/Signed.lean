module

public import Shannon.TensorLaws
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The shared signed recursion on an actual simultaneous valuation

The two substitutions go through the overlapping quotient theorem.
All the graphs here have a positive vertex. No product or quotient
laws are assumed in addition to the existence of the target valuation.
-/

noncomputable section
namespace Shannon
open Tensor
open scoped NNReal

namespace Signed

def atom (a : ℝ≥0) (ha : 0 < a) : Graph := ⟨Weighted.atom a, (), ha⟩

def sun (a b : ℝ≥0) (ha : 0 < a) : Graph :=
  ⟨Weighted.sun a b, (0 : Fin 2), ha⟩

def signed (a b c : ℝ≥0) (ha : 0 < a) : Graph :=
  ⟨Weighted.signed a b c, (0 : Fin 3), ha⟩

def pair (s : Bool) (X Y : Graph) : Graph :=
  ⟨Weighted.pair s X.val Y.val, Sum.inl X.property.choose, X.property.choose_spec⟩

def triple (X Y Z : Graph) : Graph :=
  ⟨Weighted.triple X.val Y.val Z.val, Sum.inl X.property.choose, X.property.choose_spec⟩

def product (X Y : Graph) : Graph :=
  ⟨X.val.prod Y.val, (X.property.choose,Y.property.choose),
    mul_pos X.property.choose_spec Y.property.choose_spec⟩

def two (X Y : Graph) : Fin 2 → Graph
  | 0 => X
  | 1 => Y

def three (X Y Z : Graph) : Fin 3 → Graph
  | 0 => X
  | 1 => Y
  | 2 => Z

def pairMap (X Y : Graph) : ∀ i : Fin 2, (two X Y i).val.Letter → X.val.Letter ⊕ Y.val.Letter
  | 0 => Sum.inl
  | 1 => Sum.inr

def tripleMap (X Y Z : Graph) : ∀ i : Fin 3,
    (three X Y Z i).val.Letter → X.val.Letter ⊕ Y.val.Letter ⊕ Z.val.Letter
  | 0 => Sum.inl
  | 1 => fun x => Sum.inr (Sum.inl x)
  | 2 => fun x => Sum.inr (Sum.inr x)

def pairProjection (X Y : Graph) (a b : ℝ≥0) (ha : 0 < a) :
    Projection (pair true X Y).val (sun a b ha).val (fun i => (two X Y i).val) where
  map := pairMap X Y
  projects := by
    change ∀ i j k : Fin 2, _
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [pair,pairMap,sun,Weighted.pair,Weighted.sun,S2]
  within := by
    change ∀ i : Fin 2, _
    intro i
    fin_cases i <;> exact fun _ _ _ => id
  weights := by
    change ∀ i : Fin 2, _
    intro i
    fin_cases i <;> exact fun _ => rfl

set_option maxHeartbeats 1000000 in
def tripleProjection (X Y Z : Graph) (a b c : ℝ≥0) (ha : 0 < a) :
    Projection (triple X Y Z).val (signed a b c ha).val (fun i => (three X Y Z i).val) where
  map := tripleMap X Y Z
  projects := by
    change ∀ i j k : Fin 3, _
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [triple,tripleMap,signed,Weighted.triple,Weighted.signed,Ak]
  within := by
    change ∀ i : Fin 3, _
    intro i
    fin_cases i <;> exact fun _ _ _ => id
  weights := by
    change ∀ i : Fin 3, _
    intro i
    fin_cases i <;> exact fun _ => rfl

end Signed

namespace Tensor.Global
open Signed

variable {T : Graph} (V : Global T)

theorem atom_value (a : ℝ≥0) (ha : 0 < a) :
    V.val (atom a ha) = a := by
  apply le_antisymm
  · have h := (V.bounds (atom a ha)).2
    change V.val (atom a ha) ≤ ∑ _ : Unit, (a:ℝ) at h
    simpa using h
  · exact V.singleton (atom a ha) ()

theorem sun_pair {X Y : Graph} {a b : ℝ≥0} {ha : 0 < a}
    (hx : (a:ℝ) ≤ V.val X) (hy : (b:ℝ) ≤ V.val Y) :
    V.val (sun a b ha) ≤ V.val (pair true X Y) := by
  apply V.quotient _ _ (two X Y) (pairProjection X Y a b ha)
  change ∀ i : Fin 2, _
  intro i
  fin_cases i
  · exact hx
  · exact hy

theorem signed_triple {X Y Z : Graph} {a b c : ℝ≥0} {ha : 0 < a}
    (hx : (a:ℝ) ≤ V.val X) (hy : (b:ℝ) ≤ V.val Y) (hz : (c:ℝ) ≤ V.val Z) :
    V.val (signed a b c ha) ≤ V.val (triple X Y Z) := by
  apply V.quotient _ _ (three X Y Z) (tripleProjection X Y Z a b c ha)
  change ∀ i : Fin 3, _
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- The main one-coordinate recursion with an arbitrary target. -/
theorem signed_step (v a b c : ℝ≥0) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    V.val (signed a
      (V.val (sun (v*c) (v*a+b) (mul_pos hv hc))).toNNReal
      (V.val (sun (v*b) c (mul_pos hv hb))).toNNReal ha)
      ≤ V.val (sun v 1 hv) * V.val (signed a b c ha) := by
  let X := atom a ha
  let U := pair false (atom (v*a) (mul_pos hv ha)) (atom b hb)
  let Y := pair true (atom (v*c) (mul_pos hv hc)) U
  let Z := pair true (atom (v*b) (mul_pos hv hb)) (atom c hc)
  rw [← V.multiply _ _ (Signed.product (sun v 1 hv) (signed a b c ha)) rfl]
  refine le_trans ?_ (V.transport (triple X Y Z) _ (Weighted.stepReading v a b c))
  apply V.signed_triple
  · exact (V.atom_value a ha).ge
  · rw [Real.coe_toNNReal _ (V.pos _).le]
    apply V.sun_pair (V.atom_value _ _).ge
    rw [V.additive _ _ U rfl, V.atom_value, V.atom_value, NNReal.coe_add]
  · rw [Real.coe_toNNReal _ (V.pos _).le]
    exact V.sun_pair (V.atom_value _ _).ge (V.atom_value _ _).ge

end Tensor.Global
end Shannon
