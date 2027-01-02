module

public import Shannon.Capacity
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Progressions on the torus and in powers of cyclic groups

We keep the same middle slot in every coordinate. All decimals are
exact rationals. The measure on each torus is product Haar probability.
-/

@[expose] public section
noncomputable section
namespace Shannon
open Filter Topology MeasureTheory

variable {n : ℕ}

def throughPrimes : Filter ℕ := atTop ⊓ 𝓟 {p | Nat.Prime p}
def normalized (m : ℕ) := capacity (P m) / m

/-- An ordered list has no nonconstant progression whose middle
comes before both endpoints. -/
def OrderedList (m d n : ℕ) : Prop :=
  ∃ w : Fin n → Fin d → ZMod m, Function.Injective w ∧
    ∀ i j k, w i + w k = w j + w j → i < j ∨ k < j ∨ (i = j ∧ j = k)

abbrev Torus (d : ℕ) := Fin d → UnitAddCircle

def frac (x : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 x).val

/-- The same dilation lifts every progression to a real progression. -/
def Lifts {d : ℕ} (q : ℕ) (E : Set (Torus d)) : Prop :=
  ∀ ⦃x⦄, x ∈ E → ∀ ⦃y⦄, y ∈ E → ∀ ⦃z⦄, z ∈ E → x+z = y+y →
    ∀ i, frac (q • x i) + frac (q • z i) = frac (q • y i) + frac (q • y i)

def torusRates : Set ℝ :=
  {r | ∃ (d q : ℕ) (E : Set (Torus d)), 0 < d ∧ 0 < q ∧ MeasurableSet E ∧
    Lifts q E ∧ r = volume.real E ^ (d⁻¹ : ℝ)}

def cT := sSup torusRates

def Generic (θ : Torus n) : Prop := DenseRange (fun j : ℤ => j • θ)

open scoped Classical in
def HasDensity (A : Set ℤ) (b : ℝ) : Prop :=
  Tendsto (fun m : ℕ =>
    (((Finset.Icc (-(m:ℤ)) m).filter (· ∈ A)).card : ℝ) / (2*m+1)) atTop (𝓝 b)

def RotationSet {n : ℕ} (θ : Torus n) (δ : ℝ) (A : Set ℤ) : Prop :=
  ∀ j r : ℤ, j-r ∈ A → j ∈ A → j+r ∈ A → ‖r • θ‖ < δ

def IntegerRate (R : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < R → ∀ᶠ n in atTop,
    ∃ (θ : Torus n) (A : Set ℤ) (b : ℝ),
      Generic θ ∧ HasDensity A b ∧ (R-δ)^n ≤ b ∧ RotationSet θ δ A

def loss (N : ℕ) :=
  Real.logb 2 ((N:ℝ)/rothNumberNat N) / Real.sqrt (Real.logb 2 N)

abbrev Digits (k m : ℕ) := Fin m → ZMod (2^k)

def EvenSteps {k m} (S : Finset (Digits k m)) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x+z = y+y → Even (x-y)

def proportion {X : Type} [Fintype X] (S : Finset X) : ℝ := S.card / Fintype.card X

def dyadicRates : Set ℝ :=
  {r | ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ ∃ S : Finset (Digits k m),
    EvenSteps S ∧ r = proportion S ^ (m⁻¹ : ℝ)}

def rho := sSup dyadicRates

def levels (k : ℕ) : Set ℝ :=
  {r | ∃ m : ℕ, 0 < m ∧ ∃ S : Finset (Digits k m),
    EvenSteps S ∧ r = proportion S ^ (m⁻¹ : ℝ)}

def rhoAt (k : ℕ) := sSup (levels k)

open Real in
def Jterm (p : ℕ) (z : ℝ) : ℝ :=
  exp z * (∑ i : Fin p, exp (-3 * z / (p - 1 : ℝ)) ^ i.val) / p

def J (p : ℕ) : ℝ := ⨅ z : Set.Ioi (0 : ℝ), Jterm p z

open Real in
def JlimitTerm (z : ℝ) : ℝ := (exp z - exp (-2 * z)) / (3 * z)

def Jinf : ℝ := ⨅ z : Set.Ioi (0 : ℝ), JlimitTerm z

def grid {d m : ℕ} [NeZero m] (t : Torus d) (x : Fin d → ZMod m) : Torus d :=
  fun i => ZMod.toAddCircle (x i) + t i

/-- The convex lower bound from the pooled tests, in angular length units. -/
def pooledGain (e : ℝ) : ℝ :=
  0.091*e + 0.016*max (e-0.044) 0 + 0.008*max (e-0.093) 0 +
  0.008*max (e-0.112) 0 + 0.011*max (e-0.137) 0 +
  0.056*max (e-0.151) 0 + 0.009*max (e-0.172) 0

/-- Coordinates of period two. -/
def angular (l u : ℝ) : Set UnitAddCircle :=
  (fun t : ℝ => ((t/(2:ℕ) : ℝ) : UnitAddCircle)) '' Set.Ioo l u

/-- A product after a common projection. Equality in the convexity
inequality forces the step to vanish after a second dilation. -/
def ArcWitness {G : Type} [AddCommGroup G] [MeasureSpace G]
    (E : Set G) (r : ℝ) : Prop :=
  ∃ n k s : ℕ, 0 < n ∧ ∃ A : Set (Fin n → G), MeasurableSet A ∧
    (∀ x ∈ A, ∀ i, (2^k : ℕ) • x i ∈ E) ∧
    (∃ f : (Fin n → G) → ℝ, Measurable f ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z=y+y →
        (2:ℕ)*f y ≤ f x + f z ∧ ((2:ℕ)*f y = f x + f z → (2^s : ℕ) • x = (2^s : ℕ) • y)) ∧
    r^n < volume.real A

/-- Projected capacity when both multipliers are powers of two. -/
def dyadicProjected {G : Type} [AddCommGroup G] [MeasureSpace G]
    (E : Set G) : ℝ :=
  sSup {r : ℝ | r = 0 ∨ 0 < r ∧ ArcWitness E r}

def boxPower {G : Type} (n : ℕ) (A : Set G) : Set (Fin n → G) :=
  Set.univ.pi fun _ => A

/-- A measurable set of volume at least v, with one projection
into A and one integer annihilating the equality steps. -/
def Projects {G : Type} [AddCommGroup G] [MeasureSpace G] (A : Set G) (v : ℝ) : Prop :=
  ∃ M L : ℕ, 0 < M ∧ 0 < L ∧ ∃ K : Set G, MeasurableSet K ∧
    (∀ x ∈ K, M • x ∈ A) ∧ (∃ f : G → ℝ, Measurable f ∧
      ∀ x ∈ K, ∀ y ∈ K, ∀ z ∈ K, x+z=y+y →
        (2:ℕ)*f y ≤ f x + f z ∧ ((2:ℕ)*f y = f x + f z → L • x = L • y)) ∧
    v ≤ volume.real K

/-- Projected capacity of a measurable alphabet, allowing arbitrary
positive integers for both the projection and equality steps. -/
def projected {G : Type} [AddCommGroup G] [MeasureSpace G] (A : Set G) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∃ n : ℕ, 0 < n ∧ Projects (boxPower n A) (r^n)}

/-- The two inverse branches of an extended doubled arc. -/
def separatedArcs (l e : ℝ) : Set UnitAddCircle :=
  let two : ℝ := (2:ℕ)
  let t := 1 + l/two + e
  angular (l/two) (t/two) ∪ angular 1 (1+t/two)

def IntervalWitness (e r : ℝ) := ArcWitness (angular (-e) 1) r

/-- Concatenate two alphabets in a single torus. -/
def joined {d e} (A : Set (Torus d)) (B : Set (Torus e)) : Set (Torus (d+e)) :=
  {x | (fun i => x (Fin.castAdd e i)) ∈ A ∧ (fun j => x (Fin.natAdd d j)) ∈ B}

/-- Read a finite list of measurable real functions. Each reading is convex
on progressions tied so far. If separate branches are allowed, a tie on an
active branch also records a character known up to bounded dyadic torsion.
The relation R must hold at the end of every tie. -/
def ReadsTo {n} (split : Prop) (E : Set (Torus n)) (R : Weak (Torus n)) : Prop :=
  ∃ s b : ℕ, ∃ w : Fin s → Torus n → ℝ, ∃ c : Fin s → Torus n →+ UnitAddCircle,
    ∃ D : Fin s → Set (Torus n),
    (∀ i, Measurable (w i) ∧ Measurable (c i) ∧ MeasurableSet (D i)) ∧
    ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, x+z = y+y →
      let tied := fun i =>
        w i x = w i y ∧ w i y = w i z ∧ (split → x ∈ D i → c i x = c i y)
      (∀ i, (∀ j < i, tied j) →
        (2:ℕ)*w i y ≤ w i x+w i z ∧
        (split → w i x = w i y → w i y = w i z →
          (x ∈ D i ↔ y ∈ D i) ∧ (x ∈ D i ↔ z ∈ D i) ∧
          (x ∈ D i → (2^b : ℕ) • c i x = (2^b : ℕ) • c i y))) ∧
      ((∀ i, tied i) → R x y z)

/-- In one branch the first coordinates are read on P. The remaining
coordinates may be translated as a function of the first and tested
against Q. A joint homomorphism allows permutations and dilations. -/
def TorusBlock {n d e} (split : Prop) (E : Set (Torus n))
    (P : Set (Torus d)) (Q : Set (Torus e)) : Prop :=
  ∃ f : Torus n →+ Torus d × Torus e, MeasurePreserving f ∧
    ∃ t : Torus d → Torus e, Measurable t ∧
    (∀ x, (f x).1 ∈ P → (f x).2 + t (f x).1 ∈ Q → x ∈ E) ∧
    ∃ L : ℕ, 0 < L ∧ (∀ x y, f x = f y → L • x = L • y) ∧
      ReadsTo split E (fun x y z =>
        L • (f x).1 = L • (f y).1 ∧
        t (f x).1 = t (f y).1 ∧ t (f y).1 = t (f z).1)

/-- Different branches can stop after different numbers of readings. -/
def OrderedBlocks {n} {ι : Type} {d e : ι → ℕ} (split : Prop) (A : Set (Torus n))
    (P : ∀ i, Set (Torus (d i))) (Q : ∀ i, Set (Torus (e i))) : Prop :=
  ∃ E : ι → Set (Torus n),
    (∀ i, MeasurableSet (P i) ∧ MeasurableSet (Q i) ∧ MeasurableSet (E i) ∧
      E i ⊆ A ∧ TorusBlock split (E i) (P i) (Q i)) ∧
    Pairwise (Function.onFun Disjoint E) ∧
    ReadsTo split (⋃ i, E i) (fun x y z =>
      ∀ i, (x ∈ E i ↔ y ∈ E i) ∧ (x ∈ E i ↔ z ∈ E i))

end Shannon
end
