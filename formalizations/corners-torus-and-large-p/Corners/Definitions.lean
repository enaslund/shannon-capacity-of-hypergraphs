module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.Corner.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Corners over prime fields and lifting on the torus -/

@[expose] public section
noncomputable section
namespace Corners
open Filter MeasureTheory Topology

abbrev Vec (d : ℕ) := Fin d → ℝ

def sumsIn {X : Type} [Add X] (A B C : Set X) : Set (X × X) :=
  {p | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1+p.2 ∈ C}

def unitDisk (d : ℕ) := {x : Vec d | ∑ i, (x i)^2 ≤ (1:ℝ)}

/-- Probability that two independent points of the unit ball have sum in it. -/
def ballRatio (d : ℕ) : ℝ :=
  let D := unitDisk d
  volume.real (sumsIn D D D) / volume.real D ^ 2

abbrev Space (p n : ℕ) := Fin n → ZMod p
abbrev Torus (d : ℕ) := Fin d → UnitAddCircle
abbrev Block (d : ℕ) := Set (Torus d × Torus d)

/-- Reduction of real coordinates modulo one. -/
def project (d : ℕ) : Vec d →+ Torus d where
  toFun u i := (u i : UnitAddCircle)
  map_zero' := funext fun _ => AddCircle.coe_zero (1:ℝ)
  map_add' _ _ := funext fun _ => AddCircle.coe_add (1:ℝ) _ _

def beta : ℝ := Real.sqrt 3 / 2

/-- Maximum cardinality of a set without a nontrivial corner. -/
def groupR (G : Type*) [AddCommGroup G] : ℕ :=
  sSup {k | ∃ s : Finset (G × G), IsCornerFree (s : Set (G × G)) ∧ k = s.card}

def r (p n : ℕ) := groupR (Space p n)

def gridR (N : ℕ) : ℕ :=
  sSup {k | ∃ s : Finset (ℤ × ℤ), (∀ z ∈ s, z.1 ∈ Set.Icc 1 (N:ℤ) ∧ z.2 ∈ Set.Icc 1 (N:ℤ)) ∧
    IsCornerFree (s : Set (ℤ × ℤ)) ∧ k = s.card}

def minR (N : ℕ) : ℕ := min (gridR N) (groupR (ZMod N))

def theta (p : ℕ) : ℝ :=
  sSup {x | ∃ n : ℕ, 0 < n ∧ x = (r p n : ℝ) ^ (n⁻¹ : ℝ)}

def ratio (p : ℕ) : ℝ := theta p / (p : ℝ)^2

def primes : Filter ℕ := atTop ⊓ 𝓟 {p | Nat.Prime p}

variable {d : ℕ}

/-- The player who sees x,y sends k bits. The other two players
each send one bit. Agreement decides whether the sum equals N. -/
def Exactly (N k : ℕ) : Prop :=
  ∃ (send : ℤ → ℤ → Fin (2^k)) (first second : ℤ → ℤ → Fin (2^k) → Bool),
    ∀ x ∈ Set.Icc 1 (N:ℤ), ∀ y ∈ Set.Icc 1 (N:ℤ), ∀ z ∈ Set.Icc 1 (N:ℤ),
      (first y z (send x y) = true ∧ second x z (send x y) = true) ↔ x+y+z = N

/-- A bounded measurable choice of real representatives for multiplication by q. -/
def Lift (q : ℕ) (a : Torus d → Fin d → ℝ) : Prop :=
  Measurable a ∧ (∃ M : ℝ, ∀ x i, |a x i| ≤ M) ∧
    ∀ x i, (a x i : UnitAddCircle) = q • x i

def Sums (S : Block d) : Prop :=
  ∃ (q : ℕ) (a b c : Torus d → Fin d → ℝ), 0 < q ∧ Lift q a ∧ Lift q b ∧ Lift q c ∧
    ∀ x y, (x,y) ∈ S → a x + b y = c (x+y)

def Common (S : Block d) : Prop :=
  ∃ a : Torus d → Fin d → ℝ, Lift 1 a ∧ ∀ x y, (x,y) ∈ S → a x + a y = a (x+y)

def rep (x : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 x).val

def Steps (q : ℕ) (S : Block d) : Prop :=
  ∀ x y h, (x,y) ∈ S → (x+h,y) ∈ S → (x,y+h) ∈ S → ∀ i,
    rep (q • (x+h) i) - rep (q • x i) = rep (q • (y+h) i) - rep (q • y i)

def CornersLift (S : Block d) : Prop := ∃ q : ℕ, 0 < q ∧ Steps q S

/-- A variant of the corner condition with two freely chosen lifts. -/
def FreeSteps (S : Block d) : Prop :=
  ∃ (q : ℕ) (a b : Torus d → Vec d), 0 < q ∧ Lift q a ∧ Lift q b ∧
    ∀ x y h, (x,y) ∈ S → (x+h,y) ∈ S → (x,y+h) ∈ S →
      a (x+h) - a x = b (y+h) - b y

def best (P : Block d → Prop) : ℝ :=
  sSup {t | ∃ S : Block d, MeasurableSet S ∧ P S ∧ t = volume.real S}

def v (d : ℕ) := best (@Sums d)
def v₀ (d : ℕ) := best (@Common d)
def w (d : ℕ) := best (@CornersLift d)

def cSum := sSup {x | ∃ d : ℕ, 0 < d ∧ x = v d ^ (d⁻¹ : ℝ)}
def cLift := sSup {x | ∃ d : ℕ, 0 < d ∧ x = w d ^ (d⁻¹ : ℝ)}

def cFree := sSup {x | ∃ d : ℕ, 0 < d ∧ x = best (@FreeSteps d) ^ (d⁻¹ : ℝ)}

/-- The probability of a sum staying in a set of positive finite volume. -/
def gamma (K : Set (Vec d)) : ℝ :=
  volume.real (sumsIn K K K) / volume.real K ^ 2

/-- In coordinates L the lattice is ℤᵈ. A domain contains exactly one
representative of each coset, including the boundary cosets. -/
def Fundamental (L : Vec d ≃L[ℝ] Vec d) (K : Set (Vec d)) : Prop :=
  MeasurableSet K ∧ (∃ M : ℝ, ∀ u ∈ K, ‖u‖ ≤ M) ∧
    Set.BijOn (fun u => project d (L u)) K Set.univ

def Tiles (K : Set (Vec d)) : Prop := ∃ L, Fundamental L K

/-- Best d-th root over fundamental domains of unit covolume. -/
def alpha (d : ℕ) : ℝ :=
  sSup {t | ∃ K : Set (Vec d), Tiles K ∧ volume K = 1 ∧ t = gamma K ^ (d⁻¹ : ℝ)}

open scoped Classical in
/-- Proportion of allowed additive triples for three finite colorings. -/
def allowedFraction {A : Type} {m : ℕ} [NeZero m]
    (C : Fin 3 → ZMod m → A) (ok : A → A → A → Prop) : ℝ :=
  ((Finset.univ.filter (fun z : ZMod m × ZMod m =>
    ok (C 0 z.1) (C 1 z.2) (C 2 (z.1 + z.2)))).card : ℝ) / (m:ℝ)^2

section Entropy
variable {I U V : Type}

open scoped Classical in
/-- Mass of a fiber of a discrete random variable. -/
def atomMass (P : I → ℝ) (X : I → U) (x : U) :=
  ∑' i, if X i = x then P i else 0

def conditional (P : I → ℝ) (Y : I → V) (X : I → U) (i : I) :=
  atomMass P (fun j => (X j,Y j)) (X i,Y i) / atomMass P X (X i)

def entropy (P : I → ℝ) := ∑' i, -P i * Real.log (P i)

def condEntropy (P : I → ℝ) (Y : I → V) (X : I → U) :=
  ∑' i, -P i * Real.log (conditional P Y X i)

def maxAxis (g : Fin 3 → ℝ) := Finset.univ.sup' Finset.univ_nonempty g

/-- Gain from CRT residues, averaged over the three axes. Conditioning
on a constant gives the ordinary entropy of a marginal. -/
def residueRate (p m : ℕ) (P : I → ℝ) (W : Fin 3 → I → ℤ) :=
  let X := fun l i => (W l i : ZMod p)
  let A := fun l i => (W l i : ZMod m)
  let U := fun l i => (W l i : ZMod (p*m))
  entropy P - (2/3)*((∑ l, (condEntropy P (U l) (fun _ => ()) - condEntropy P (X l) (fun _ => ()))) +
    ∑ l, condEntropy P (W l) (fun i => (U l i,A (l+1) i)))

end Entropy

def gaussian (v t : ℝ) := Real.exp (-(t^2)/(2*v)) / Real.sqrt (2*Real.pi*v)

open scoped Classical in
def HasDensity (A : Set (ℤ × ℤ)) (b : ℝ) : Prop :=
  Tendsto (fun m : ℕ =>
    let I := Finset.Icc (-(m:ℤ)) (m:ℤ)
    (((I ×ˢ I).filter (· ∈ A)).card : ℝ) / (2*m+1)^2) atTop (𝓝 b)

def IntLift (θ : Torus d) (f : ℤ → Fin d → ℝ) : Prop :=
  (∃ M : ℝ, ∀ j i, |f j i| ≤ M) ∧ ∀ j i, (f j i : UnitAddCircle) = j • θ i

def IntSums (θ : Torus d) (_ : ℝ) (A : Set (ℤ × ℤ)) : Prop :=
  ∃ f g h, IntLift θ f ∧ IntLift θ g ∧ IntLift θ h ∧
    ∀ r s, (r,s) ∈ A → f r + g s = h (r+s)

def IntSteps (θ : Torus d) (δ : ℝ) (A : Set (ℤ × ℤ)) : Prop :=
  ∀ r s j, (r,s) ∈ A → (r+j,s) ∈ A → (r,s+j) ∈ A → ‖j • θ‖ < δ

def intRates (P : ∀ {d : ℕ}, Torus d → ℝ → Set (ℤ × ℤ) → Prop) : Set ℝ :=
  {l | l ∈ Set.Icc (0:ℝ) 1 ∧ ∀ δ : ℝ, 0 < δ → δ < l → ∀ᶠ d : ℕ in atTop,
    ∃ (θ : Torus d) (A : Set (ℤ × ℤ)) (b : ℝ), DenseRange (fun j : ℤ => j • θ) ∧
      HasDensity A b ∧ (l-δ)^d ≤ b ∧ P θ δ A}

end Corners
