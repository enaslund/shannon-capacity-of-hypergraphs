module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Torus capacity for three-term arithmetic progressions

This file depends only on Mathlib. The proof of Results is
TorusNote.main_results in the root module.
-/

noncomputable section
namespace TorusNote
open MeasureTheory Filter
open scoped Topology

/-- The coordinatewise representative in [0,1). -/
def representative {d : ℕ} (x : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  fun i => (AddCircle.equivIco 1 0 (x i)).val

def LiftCondition {d : ℕ} (q : ℕ) (S : Set (UnitAddTorus (Fin d))) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = (2:ℕ) • y →
    representative (q • x) + representative (q • z) = (2:ℕ) • representative (q • y)

def rate {d : ℕ} (S : Set (UnitAddTorus (Fin d))) : ℝ :=
  volume.real S ^ (d⁻¹ : ℝ)

def torusCapacity : ℝ :=
  sSup {a : ℝ | ∃ (d q : ℕ) (S : Set (UnitAddTorus (Fin d))),
    0 < d ∧ 0 < q ∧ MeasurableSet S ∧ LiftCondition q S ∧ a = rate S}

open Classical in
def window (A : Set ℤ) (m : ℕ) := (Finset.Icc (-(m:ℤ)) m).filter fun z => z ∈ A

/-- Symmetric natural density. -/
def HasDensity (A : Set ℤ) (b : ℝ) : Prop :=
  Tendsto (fun m : ℕ => ((window A m).card : ℝ) / (2 * (m:ℝ) + 1)) atTop (𝓝 b)

def Generic {n} (θ : UnitAddTorus (Fin n)) := DenseRange (fun j : ℤ => j • θ)

def StepBound {n} (A : Set ℤ) (θ : UnitAddTorus (Fin n)) (δ : ℝ) : Prop :=
  ∀ j r : ℤ, j - r ∈ A → j ∈ A → j + r ∈ A → ‖r • θ‖ < δ

def Admissible (l : ℝ) : Prop :=
  l ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ δ : ℝ, 0 < δ → δ < l → ∀ᶠ n : ℕ in atTop,
    ∃ (A : Set ℤ) (θ : UnitAddTorus (Fin n)) (b : ℝ), HasDensity A b ∧
      (l - δ)^n ≤ b ∧ Generic θ ∧ StepBound A θ δ

def r3Field (p n : ℕ) [NeZero p] :=
  addRothNumber (Finset.univ : Finset (Fin n → ZMod p))

/-- The value at zero is irrelevant to the limit along primes. -/
def fieldTerm (p n : ℕ) : ℝ :=
  if hp : p ≠ 0 then
    letI : NeZero p := ⟨hp⟩
    (r3Field p n : ℝ) ^ (n⁻¹ : ℝ) / p
  else 0

def primeLiminf :=
  liminf (fun p => limUnder atTop (fieldTerm p)) (atTop ⊓ 𝓟 {p | Nat.Prime p})

def JInfinity : ℝ :=
  ⨅ s : Set.Ioi (0 : ℝ), Real.exp (s.val/3) * (1-Real.exp (-s.val)) / s.val

def coefficient (a : ℝ) := Real.sqrt (8 * Real.logb 2 (1/a))

/-- The assertions of the note. The two conjectures are separate. -/
structure Results : Prop where
  equivalence : IsGreatest {l : ℝ | Admissible l} torusCapacity
  converse : ∀ {n : ℕ} {A : Set ℤ} {θ : UnitAddTorus (Fin n)} {β δ : ℝ},
    0 < n → 0 < δ → δ < 1 → HasDensity A β → Generic θ → StepBound A θ δ →
      (1-δ) * β ^ (n⁻¹ : ℝ) ≤ torusCapacity
  half : 1/2 ≤ torusCapacity
  odd : ∀ {d q : ℕ} {S : Set (UnitAddTorus (Fin d))},
    Odd q → MeasurableSet S → LiftCondition q S → volume.real S ≤ (1/2:ℝ)^d
  finite_field : ∀ {d q p : ℕ} [NeZero p] {S : Set (UnitAddTorus (Fin d))},
    0 < d → MeasurableSet S → LiftCondition q S → q.Coprime p → ∀ k : ℕ,
    ((p:ℝ) * rate S) ^ (k*d) / (1 + (↑(k*d):ℝ) * (p:ℝ)^2) ≤ r3Field p (k*d)
  inner_limit : ∀ p : ℕ, p.Prime → ∃ b, Tendsto (fieldTerm p) atTop (𝓝 b)
  prime_bounds : torusCapacity ≤ primeLiminf ∧ primeLiminf ≤ JInfinity
  digits : 0.8414343723 < JInfinity ∧ JInfinity < 0.8414343724
  finite_integer : ∀ {d q k N : ℕ} {S : Set (UnitAddTorus (Fin d))},
    0 < d → 0 < q → MeasurableSet S → LiftCondition q S → 0 < k → 0 < N →
    (N:ℝ) * rate S ^ (k*d) / (1 + 16 * (↑(k*d):ℝ) * (N:ℝ) ^ (2 / (↑(k*d):ℝ))) ≤
      rothNumberNat N
  behrend : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    (N:ℝ) * (2:ℝ) ^ (-((coefficient torusCapacity + ε) * Real.sqrt (Real.logb 2 N))) ≤
      rothNumberNat N
  limsup_bound : limsup (fun N : ℕ => Real.logb 2 ((N:ℝ)/rothNumberNat N) /
    Real.sqrt (Real.logb 2 N)) atTop ≤ coefficient torusCapacity

end TorusNote
