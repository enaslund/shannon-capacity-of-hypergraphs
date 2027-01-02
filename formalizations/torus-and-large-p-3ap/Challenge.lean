module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Progressions on the torus and in powers of cyclic groups

We keep the same middle slot in every coordinate. All decimals are
exact rationals. The measure on each torus is product Haar probability.
-/

@[expose] public section
noncomputable section
namespace Shannon
open Filter Topology MeasureTheory

abbrev Weak (α : Type) := α → α → α → Prop

variable {α ι : Type} {n : ℕ}

def IsCode (H : Weak α) (w : ι → Fin n → α) : Prop :=
  ∀ i j k, (∀ t, H (w i t) (w j t) (w k t)) → i = j ∧ j = k

def rates (H : Weak α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (Fintype.card ι : ℝ) ^ (n⁻¹ : ℝ)}

/-- The supremum over all positive word lengths. -/
def capacity (H : Weak α) : ℝ := sSup (rates H)

/-- Ranks need not distinguish labels that are never compared. -/
def DirectedOrder {α : Type} (H : Weak α) (r : α → ℕ) : Prop :=
  ∀ i j k, H i j k → r i < r j ∨ r k < r j ∨ (i = j ∧ j = k)

/-- A finite relation containing its diagonal. -/
structure Graph where
  Letter : Type
  [finite : Fintype Letter]
  H : Weak Letter
  diag : ∀ x, H x x x

attribute [instance] Graph.finite
instance : CoeSort Graph Type := ⟨Graph.Letter⟩

namespace Graph

noncomputable def cap (G : Graph) := capacity G.H

def prod (G F : Graph) : Graph where
  Letter := G × F
  H x y z := G.H x.1 y.1 z.1 ∧ F.H x.2 y.2 z.2
  diag _ := ⟨G.diag _, F.diag _⟩

infixr:70 " ⊠ " => Shannon.Graph.prod

/-- A map into the parent which reflects every weak triple. -/
def Reads (G F : Graph) (f : G → F) : Prop :=
  ∀ i j k, F.H (f i) (f j) (f k) → G.H i j k

/-- Each nonconstant triple of labels has an endpoint before its middle.
Triples within a block are reflected in its alphabet. -/
def Blocks {ι : Type} (G : Graph) (B : ι → Graph) (f : ∀ i, B i → G) (r : ι → ℕ) : Prop :=
  (∀ i, Reads (B i) G (f i)) ∧
    ∀ i j k x y z, G.H (f i x) (f j y) (f k z) →
      r i < r j ∨ r k < r j ∨ (i = j ∧ j = k)

end Graph

def P (m : ℕ) : Weak (ZMod m) := fun x y z => x + z = y + y

def induced {G : Type} [Add G] (s : Set G) : Weak s :=
  fun x y z => (x : G) + z.val = y.val + y.val

def arc (m n : ℕ) (a : ZMod m) : Set (ZMod m) :=
  Set.range fun i : Fin n => a + (i.val : ZMod m)

def throughPrimes : Filter ℕ := atTop ⊓ 𝓟 {p | Nat.Prime p}
def normalized (m : ℕ) := capacity (P m) / m

/-- An ordered list has no nonconstant progression whose middle
comes before both endpoints. -/
def OrderedList (m d n : ℕ) : Prop :=
  ∃ w : Fin n → Fin d → ZMod m, Function.Injective w ∧
    ∀ i j k, w i + w k = w j + w j → i < j ∨ k < j ∨ (i = j ∧ j = k)

abbrev Torus (d : ℕ) := Fin d → UnitAddCircle

/-- Every nonempty finite subset has a point that is not the
midpoint of two distinct elements. -/
def Reducible {G : Type} [Add G] (s : Set G) : Prop :=
  ∀ F : Finset G, ↑F ⊆ s → F.Nonempty →
    ∃ y ∈ F, ∀ x ∈ F, ∀ z ∈ F, x + z = y + y → x = z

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

/-- Weak triples of a disjoint union stay in one component. -/
def disjoint {α β : Type} (X : Weak α) (Y : Weak β) : Weak (α ⊕ β)
  | .inl x, .inl y, .inl z => X x y z
  | .inr x, .inr y, .inr z => Y x y z
  | _, _, _ => False

def paired {α β : Type} (X : Weak α) (Y : Weak β) : Weak (α × β) :=
  fun x y z => X x.1 y.1 z.1 ∧ Y x.2 y.2 z.2

/-- The four simultaneous inequalities for intervals of sizes 55 and 59. -/
def CubePrices (x y : ℝ) : Prop :=
  43*x^2 + 298*x + 6082 ≤ x^3 ∧
  43*y^2 + 134*y + 15283 ≤ x*y^2 ∧
  35*x^2 + 648*x + 9788 ≤ y*x^2 ∧
  35*y^2 + 122*y + 38812 ≤ y^3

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

/-- The extremal function has the capacity as its exponential growth rate. -/
theorem cyclic_rate (m : ℕ) [NeZero m] :
    Tendsto (fun n => (addRothNumber (Finset.univ : Finset (Fin n → ZMod m)) : ℝ) ^ (n⁻¹ : ℝ))
      atTop (𝓝 (capacity (P m))) := by
  sorry

/-- The uniform bound includes composite odd moduli. -/
theorem odd_capacity (m : ℕ) (hm : Odd m) (h : 3 ≤ m) :
    0.584400 * (m : ℝ) < capacity (P m) := by
  sorry

/-- A set above the stated threshold exists at every sufficiently large length. -/
theorem large_ap_free_sets (m : ℕ) (hm : Odd m) (h : 3 ≤ m) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Set (Fin n → ZMod m), S.Finite ∧ ThreeAPFree S ∧
      (0.584400 * (m : ℝ)) ^ n < S.ncard := by
  sorry

/-- The lower limit along primes. -/
theorem large_prime_lower : 0.584400 < liminf normalized throughPrimes := by
  sorry

/-- A single torus set gives an ordering on every translated odd grid.
The dimension is independent of the modulus. -/
theorem common_odd_grids :
    ∃ d : ℕ, 0 < d ∧ ∃ E : Set (Torus d), MeasurableSet E ∧ (0.584400:ℝ)^d < volume.real E ∧
      ∀ (m : ℕ) [NeZero m], Odd m →
        (∀ t, Reducible (grid (m := m) t ⁻¹' E)) ∧
        OrderedList m d ⌈(m:ℝ)^d * volume.real E⌉₊ := by
  sorry

/-- The shared test, wide midpoint and paired midpoint estimates. -/
theorem finite_modulus_bounds (m : ℕ) (hm : Odd m) (h : 3 ≤ m) :
    0.584265 * (m : ℝ) + 0.020 * min 1 (0.0014*(m:ℝ)) < capacity (P m) ∧
    0.581283 * (m : ℝ) + 0.0365 ≤ capacity (P m) ∧
    0.58128 * (m : ℝ) + (if m % 4 = 1 then 0.065 else 0.068) ≤ capacity (P m) ∧
    0.5805185349 * (m : ℝ) + (if m % 4 = 1 then 0.216 else 0.272) ≤ capacity (P m) := by
  sorry

/-- Further additive estimates from the overlapping recursions. -/
theorem overlap_bounds (m : ℕ) (hm : Odd m) (h : 3 ≤ m) :
    0.583031 * (m : ℝ) + 0.041 ≤ capacity (P m) ∧
    0.583104 * (m : ℝ) + 0.047 ≤ capacity (P m) ∧
    0.583336 * (m : ℝ) + 0.040 ≤ capacity (P m) ∧
    0.583441 * (m : ℝ) + 0.030 ≤ capacity (P m) ∧
    0.583610 * (m : ℝ) + 0.013 ≤ capacity (P m) ∧
    0.583875 * (m : ℝ) + 0.0044 ≤ capacity (P m) := by
  sorry

/-- Uniform refinements of the joint, signed and apex corrections,
and the sharper alignment and reset comparisons. -/
theorem overlap_refinements (m : ℕ) (hm : Odd m) (h : 3 ≤ m) :
    let t := min 1 (0.0014*(m:ℝ))
    0.58342502 * (m:ℝ) + 0.022 < capacity (P m) ∧
    0.58344102 * (m:ℝ) + 0.030 < capacity (P m) ∧
    0.583875 * (m:ℝ) + 0.0067 < capacity (P m) ∧
    0.584001 * (m:ℝ) + max 0.0007 (0.0082*t) < capacity (P m) ∧
    0.584113 * (m:ℝ) + max 0.0012 (0.017*t) < capacity (P m) ∧
    0.584265 * (m:ℝ) + max 0.0017 (0.020*t) < capacity (P m) := by
  sorry

/-- The two ordered lists, with the size rounded up in each dimension. -/
theorem ordered_planes_and_cubes (m : ℕ) (hm : Odd m) (h : 3 ≤ m) :
    OrderedList m 2 ⌈(17-6*Real.sqrt 2)/28 * (m:ℝ)^2⌉₊ ∧
    OrderedList m 3 ⌈543161644601/3083246208000 * (m:ℝ)^3⌉₊ := by
  sorry

/-- The full size of any such list contributes to the capacity bound. -/
theorem ordered_list_bound {m d n : ℕ} [NeZero m] (hd : 0 < d) (h : OrderedList m d n) :
    (n : ℝ) ≤ capacity (P m) ^ d := by
  sorry

/-- The exact one-dimensional maximum and a rational plane on the 101-grid. -/
theorem line_and_plane :
    (∀ m n : ℕ, Odd m → (OrderedList m 1 n ↔ 2*n ≤ m+1)) ∧
    (∀ n : ℕ, n ≤ 3113 → OrderedList 101 2 n) := by
  sorry

/-- The continuous plane permits ordinary removal at the exact stated area. -/
theorem reducible_plane :
    ∃ E : Set (Torus 2), MeasurableSet E ∧ Reducible E ∧
      volume.real E = (17-6*Real.sqrt 2)/28 := by
  sorry

/-- The weighted square and cube bounds. -/
theorem weighted_bounds (m : ℕ) (hm : Odd m) (h : 3 ≤ m) :
    0.304836484 * (m : ℝ)^2 < capacity (P m)^2 ∧
    0.176606601 * (m : ℝ)^3 < capacity (P m)^3 := by
  sorry

/-- Any interval of this length works, including intervals that wrap around zero. -/
theorem interval_quotient (m n : ℕ) (hm : Odd m) (lo : m < 2*n) (hi : 10*n ≤ 7*m)
    (a : ZMod m) :
    m/2 + 0.091 * (n - m/2) < capacity (induced (arc m n a)) := by
  sorry

/-- The convex grid estimate and its improvement at relative length 59/100. -/
theorem pooled_intervals (m n : ℕ) (hm : Odd m) (hn : 0 < n) (a : ZMod m) :
    (∀ e : ℝ, 0 < e → e ≤ 1/4 → (m:ℝ)*(1+e) ≤ 2*n →
      (1 + pooledGain e)/2 * m < capacity (induced (arc m n a))) ∧
    (59*m ≤ 100*n → 0.51233 * (m:ℝ) < capacity (induced (arc m n a))) := by
  sorry

/-- Both comparisons for the interval with 59 points. Every point of
the original interval is itself a proper midpoint. -/
theorem interval_101 (a : ZMod 101) :
    let X := capacity (induced (arc 101 59 a))
    (35*X^2 + 101*X + 39697 ≤ X^3 ∧ 35*X + 865 ≤ X^2 ∧ 51.765 < X) ∧
    ∀ y ∈ arc 101 59 a, ∃ x ∈ arc 101 59 a, ∃ z ∈ arc 101 59 a, x ≠ z ∧ x+z = y+y := by
  sorry

/-- Each mixed target has its own simultaneous prices. The numerical bounds
are on the two target capacities and the individual intervals. -/
theorem mixed_cubes (a b : ZMod 101) :
    let X := induced (arc 101 55 a)
    let Y := induced (arc 101 59 b)
    51.15053 < capacity X ∧ 51.81235 < capacity Y ∧
    103.0916 < capacity (disjoint X Y) ∧ 2656.89 < capacity (paired X Y) ∧
    (∃ x y, capacity X ≤ x ∧ capacity Y ≤ y ∧ CubePrices x y ∧
      x + y ≤ capacity (disjoint X Y)) ∧
    (∃ x y, capacity X ≤ x ∧ capacity Y ≤ y ∧ CubePrices x y ∧
      x * y = capacity (paired X Y)) := by
  sorry

/-- An ordered quotient retains the full sum of the label weights
up to a polynomial factor in the word length. -/
theorem ordered_weights {α : Type} [Fintype α] {H : Weak α} {r : α → ℕ}
    (h : ∀ x, H x x x) (ord : DirectedOrder H r) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (n : ℕ) :
    (∃ (ι : Type) (_ : Fintype ι) (x : ι → Fin n → α),
      IsCode H x ∧ (∑ a, w a)^n ≤ (n+1:ℝ)^Fintype.card α * ∑ j, ∏ t, w (x j t)) ∧
    (∀ {ι : Type} [Fintype ι] {x : ι → Fin n → α}, IsCode H x →
      (∑ j, ∏ t, w (x j t)) ≤ (∑ a, w a)^n) := by
  sorry

/-- One multiplicative price per finite relation, exact at the target.
An ordered quotient may keep an arbitrary additional factor. -/
theorem finite_prices (T : Graph) :
    ∃ W : Graph → ℝ, W T = T.cap ∧
      (∀ G, G.cap ≤ W G ∧ W G ≤ Fintype.card G) ∧
      (∀ G F, W (G ⊠ F) = W G * W F) ∧
      ∀ {ι : Type} [Fintype ι] {G : Graph} {B : ι → Graph} {f : ∀ i, B i → G} {r : ι → ℕ},
        G.Blocks B f r → (∑ i, W (B i)) ≤ W G ∧ (∑ i, (B i).cap) ≤ G.cap ∧
          ∀ F : Graph, (∑ i, (F ⊠ B i).cap) ≤ (F ⊠ G).cap := by
  sorry

/-- The unconditional torus bound, with a witness using a power of two. -/
theorem torus_lower :
    0.583100 < cT ∧
    ∃ d s : ℕ, 0 < d ∧ ∃ E : Set (Torus d), MeasurableSet E ∧ Lifts (2^s) E ∧
      (0.583100 : ℝ)^d < volume.real E := by
  sorry

/-- Both unconditional bounds for symmetric density on the integers. -/
theorem rotation_bounds :
    0.582920 < cT ∧ IntegerRate 0.582920 ∧ IntegerRate 0.583100 := by
  sorry

/-- One may prescribe any dense rotation in each sufficiently large dimension. -/
theorem prescribed_rotations {R δ : ℝ} (hR : R ≤ cT) (hδ : 0 < δ) (hδ' : δ < R) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : Torus n, Generic θ →
      ∃ (A : Set ℤ) (b : ℝ), HasDensity A b ∧ (R-δ)^n ≤ b ∧ RotationSet θ δ A := by
  sorry

/-- The finite Behrend estimate and its logarithmic consequence. -/
theorem behrend_bounds :
    (∃ C : ℝ, 0 < C ∧ ∀ N n : ℕ, 0 < N → 0 < n →
      (N:ℝ) * (C * 0.583100^n) ≤
        (1+16*n*((N:ℝ)^((n:ℝ)⁻¹))^2) * rothNumberNat N) ∧
    limsup loss atTop ≤ Real.sqrt (8*Real.logb 2 (1/cT)) := by
  sorry

/-- Unconditional interval recursion, with a common projection and a finite removal rule. -/
theorem torus_interval_bound {e : ℝ} (he : 0 < e) (hs : e ≤ 0.4) :
    ∃ n k s : ℕ, 0 < n ∧ ∃ A : Set (Torus n), MeasurableSet A ∧
      (∀ x ∈ A, ∀ i, ∃ t ∈ Set.Ioo (-e) 1,
        ((t/2 : ℝ) : UnitAddCircle) = (2^k : ℕ) • x i) ∧
      (∀ F : Finset (Torus n), ↑F ⊆ A → F.Nonempty →
        ∃ y ∈ F, ∀ x ∈ F, ∀ z ∈ F, x+z=y+y → (2^s : ℕ) • x = (2^s : ℕ) • y) ∧
      ((1 + 0.091 * e) / 2)^n < volume.real A := by
  sorry

/-- Measurable potentials for the linear gain, the pooled convex
estimate and the two-coordinate test at width 0.18. -/
theorem torus_interval_prices :
    (∀ e : ℝ, 0 < e → e ≤ 0.4 → ArcWitness (angular (-e) 1) ((1 + 0.091*e)/2)) ∧
    (∀ e : ℝ, 0 < e → e ≤ 1/4 → ArcWitness (angular (-e) 1) ((1 + pooledGain e)/2)) ∧
    ArcWitness (angular (-0.18) 1) 0.51233 := by
  sorry

/-- A witness transfers to every odd grid, with no endpoint rounding loss. -/
theorem interval_transfer {e r : ℝ} {m n : ℕ} (h : ArcWitness (angular (-e) 1) r)
    (hm : Odd m) (hn : 0 < n) (hlen : (m:ℝ)*(1+e) ≤ 2*n) (a : ZMod m) :
    r*m < capacity (induced (arc m n a)) := by
  sorry

/-- The full circle gives the lifting capacity. Restricting the two
multipliers to powers of two gives a lower bound for any alphabet. -/
theorem projected_circle :
    projected (Set.univ : Set UnitAddCircle) = cT ∧
    ∀ E : Set UnitAddCircle, MeasurableSet E →
      0 ≤ dyadicProjected E ∧ dyadicProjected E ≤ projected E ∧ projected E ≤ volume.real E := by
  sorry

/-- Grouping copies is exact. In a mixed product one may charge one
factor at its volume and the other at its projected capacity. -/
theorem projected_products {d e : ℕ} {A : Set (Torus d)} {B : Set (Torus e)}
    (ha : MeasurableSet A) (hb : MeasurableSet B) :
    (∀ n, projected (boxPower n A) = projected A ^ n) ∧
    projected A * projected B ≤ projected (A ×ˢ B) ∧
    projected (A ×ˢ B) ≤ projected A * volume.real B ∧
    projected (A ×ˢ B) ≤ volume.real A * projected B := by
  sorry

/-- Multiplicative upper prices for every measurable alphabet, exact at A.
Shared decisions are unconditional. Distinguishing preimages uses the
hypothesis on dyadic differences. -/
theorem torus_prices {split : Prop} {n : ℕ} {A : Set (Torus n)}
    (ok : split → rho = 1) (ha : MeasurableSet A) :
    ∃ W : ∀ n, Set (Torus n) → ℝ,
      W n A = projected A ∧
      (∀ d E, MeasurableSet E → projected E ≤ W d E ∧ W d E ≤ volume.real E) ∧
      (∀ d E F, MeasurableSet E → MeasurableSet F → E ⊆ F → W d E ≤ W d F) ∧
      (∀ d e E F, MeasurableSet E → MeasurableSet F →
        W (d+e) (joined E F) = W d E * W e F) ∧
      ∀ {m : ℕ} {ι : Type} [Fintype ι] {a b : ι → ℕ} {T : Set (Torus m)}, MeasurableSet T →
        ∀ {P : ∀ i, Set (Torus (a i))} {Q : ∀ i, Set (Torus (b i))},
          OrderedBlocks split T P Q →
            ∑ i, volume.real (P i) * W (b i) (Q i) ≤ W m T := by
  sorry

/-- A product can be retained in every terminal branch. The same
inequality holds with a common measurable alphabet appended. -/
theorem torus_blocks {split : Prop} {n : ℕ} {A : Set (Torus n)}
    {ι : Type} [Fintype ι] {d e : ι → ℕ}
    {P : ∀ i, Set (Torus (d i))} {Q : ∀ i, Set (Torus (e i))}
    (ok : split → rho = 1) (ha : MeasurableSet A) (h : OrderedBlocks split A P Q) :
    (∑ i, volume.real (P i) * projected (Q i)) ≤ projected A ∧
    ∀ {k : ℕ} {D : Set (Torus k)}, MeasurableSet D →
      ∑ i, volume.real (P i) * projected (Q i ×ˢ D) ≤ projected (A ×ˢ D) := by
  sorry

/-- Interval products, including the half interval and the two-letter cubic. -/
theorem projected_intervals :
    (∀ e : ℝ, 0 ≤ e → e ≤ 1/2 →
      1 ≤ 2*dyadicProjected (angular (-e) 1) ∧ 2*projected (angular (-e) 1) ≤ 1+e) ∧
    (∀ e : ℝ, 0 ≤ e → e ≤ 1/4 →
      1 + pooledGain e ≤ 2*projected (angular (-e) 1)) ∧
    (let u := 2*projected (angular (-0.18) 1)
     1.02466 < u ∧ 0.9508560913*u + 1.2718140366 ≤ (2+(u-1)/0.18)*u^2) := by
  sorry

/-- Simultaneous values at an arbitrary target, including the spare
preimage formula and the joint integral bound for separated arcs. -/
theorem common_arc_prices (A : Set UnitAddCircle) (ha : MeasurableSet A) :
    let prices := fun (C : Set UnitAddCircle → ℝ) (split : Prop) =>
      ∃ W : Set UnitAddCircle → ℝ,
        W A = C A ∧
        (∀ E, MeasurableSet E → C E ≤ W E ∧ W E ≤ volume.real E) ∧
        (∀ E F, MeasurableSet E → MeasurableSet F → E ⊆ F → W E ≤ W F) ∧
        (let g := fun f : ℝ => 2*W (angular (-f) 1)-1
         let η := sSup (insert (0:ℝ)
           ((fun f => (f-f^2/(4-6*f)-3*g f)/(1+g f)) '' Set.Ioc (0:ℝ) 0.193))
         ∃ c : ℝ, 0 ≤ c ∧ 0 ≤ η ∧ Monotone g ∧
          (∀ e : ℝ, 0 < e → e ≤ 1/2 → e*c ≤ g e) ∧
          (split → ∀ l e : ℝ, 0 ≤ l → 0 < e → 2*e ≤ 1-l/2 →
            1+e*c ≤ 2*W (separatedArcs l e)) ∧
          0.00274 ≤ (∫ t in (0:ℝ)..0.194, g t) ∧
          0.0038684 ≤ (∫ t in (0:ℝ)..0.194, g t) + 0.094^2*c ∧
          0.0038684 < (∫ t in (0:ℝ)..0.193, g t) + 0.089^2*c ∧
          (∀ l e : ℝ, 0 < e → 2*e ≤ l → 2*e ≤ 1-l/2 →
            let w := 2*W (separatedArcs l e)
            1+e*η ≤ w ∧ ∀ f : ℝ, 0 < f → f ≤ 0.4 →
              1+e*((f-f^2/(4-6*f)-3*g f)/(1+g f)) ≤ w) ∧
          0.0033615 < (∫ t in (0:ℝ)..0.193, g t) + 0.089^2 * η)
    prices projected (rho = 1) ∧ prices dyadicProjected False := by
  sorry

/-- A finite sequence of readings transfers under the same dyadic
hypothesis as the block inequality. On odd grids the transfer is
unconditional. Shared choices allow every coprime modulus. -/
theorem reading_transfer {split : Prop} {d q : ℕ} {E : Set (Torus d)}
    (hd : 0 < d) (hq : 0 < q) (he : MeasurableSet E)
    (h : ReadsTo split E (fun x y _ => q • x = q • y)) :
    ((split → rho = 1) → volume.real E ^ (d⁻¹ : ℝ) ≤ cT) ∧
    (¬split → ∀ F : Finset (Torus d), ↑F ⊆ E → F.Nonempty →
      ∃ y ∈ F, ∀ x ∈ F, ∀ z ∈ F, x+z=y+y → q • x = q • y) ∧
    ∀ (m : ℕ) [NeZero m], q.Coprime m → (split → Odd m) →
      (∀ t, Reducible (grid (m := m) t ⁻¹' E)) ∧
      volume.real E ^ (d⁻¹ : ℝ) ≤ capacity (P m) / m := by
  sorry

/-- General dyadic transfer for sequential measurable readings. -/
theorem dyadic_transfer {d B : ℕ} {E : Set (Torus d)} (hd : 0 < d) (he : MeasurableSet E)
    (f : Fin d → Torus d → ℝ) (hf : ∀ i, Measurable (f i))
    (h : ∀ i, ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, x+z=y+y →
      (∀ j < i, x j = y j ∧ y j = z j) →
      2*f i y ≤ f i x + f i z ∧ (f i x = f i y → (2^B : ℕ) • x i = (2^B : ℕ) • y i)) :
    rho^B * volume.real E ^ (d⁻¹ : ℝ) ≤ cT := by
  sorry

/-- The stronger torus bound is conditional on the joint dyadic supremum. -/
theorem dyadic_conditional (h : rho = 1) : 0.584400 < cT ∧ IntegerRate 0.584400 := by
  sorry

/-- Explicit Behrend exponents, unconditionally and under the dyadic hypothesis. -/
theorem behrend_sets :
    let bound := fun C : ℝ => limsup loss atTop < C ∧ ∀ᶠ N : ℕ in atTop,
      ∃ S ⊆ Finset.range N, ThreeAPFree (S : Set ℕ) ∧
        (N:ℝ) < S.card * (2:ℝ) ^ (C * Real.sqrt (Real.logb 2 N))
    bound 2.495091 ∧ (rho = 1 → bound 2.489935) := by
  sorry

/-- The dyadic obstruction holds at every fixed exponent. -/
theorem fixed_powers :
    rhoAt 1 = 1/2 ∧ 3/4 ≤ rhoAt 2 ∧
    (∀ k, 0 < k → rhoAt k < 1) ∧
    (∀ k l, 0 < k → k ≤ l → rhoAt k ≤ rhoAt l) ∧
    Tendsto rhoAt atTop (𝓝 rho) ∧ rho ≤ 1 := by
  sorry

/-- A finite-dimensional layer modulo four. -/
theorem mod_four_layer (n : ℕ) :
    ∃ S : Finset (Digits 2 n), EvenSteps S ∧ (3/4:ℝ)^n / (n+1) ≤ proportion S := by
  sorry

/-- Sampling a torus set on a grid whose order is coprime to the dilation. -/
theorem dilated_transfer {d q m : ℕ} [NeZero m] {E : Set (Torus d)} (hd : 0 < d)
    (hE : MeasurableSet E) (h : Lifts q E) (hc : q.Coprime m) :
    volume.real E ^ (d⁻¹ : ℝ) ≤ capacity (P m) / m := by
  sorry

/-- For a lifting set, ordinary removal reduces to removal within
the fibres of its dilation. -/
theorem lifting_removal {d q : ℕ} {E : Set (Torus d)} (h : Lifts q E) :
    (∀ F : Finset (Torus d), ↑F ⊆ E → F.Nonempty →
      ∃ y ∈ F, ∀ x ∈ F, ∀ z ∈ F, x+z=y+y → q • x = q • y) ∧
    (Reducible E ↔ ∀ t, Reducible {x ∈ E | q • x = t}) ∧
    (∀ A ⊆ E, q ∣ 2 ∨ A.InjOn (fun x => q • x) → Reducible A) := by
  sorry

/-- A half bound for every lifting set, and the obstruction at odd dilation. -/
theorem lifting_measure {d q : ℕ} {E : Set (Torus d)} (hd : 0 < d) (hq : 0 < q)
    (hE : MeasurableSet E) (h : Lifts q E) :
    volume.real E ≤ 1/2 ∧ (Odd q → volume.real E ≤ (1/2)^d) := by
  sorry

/-- Reducible sets and lifting sets at coprime moduli permit removal
on every translate of the grid. -/
theorem grid_removal {m d : ℕ} [NeZero m] {E : Set (Torus d)}
    (h : Reducible E ∨ ∃ q, Lifts q E ∧ q.Coprime m) :
    ∀ t, Reducible (grid (m := m) t ⁻¹' E) := by
  sorry

/-- A single sampled list supplies explicit finite sets at every product length. -/
theorem ordered_grid_transfer {m d : ℕ} [NeZero m] {E : Set (Torus d)}
    (hm : Odd m) (hE : MeasurableSet E) (h : ∀ t, Reducible (grid (m := m) t ⁻¹' E)) :
    ∃ k : ℕ, (m:ℝ)^d * volume.real E ≤ k ∧ OrderedList m d k ∧
      ∀ n : ℕ, ∃ S : Set (Fin (n*d) → ZMod m), S.Finite ∧ ThreeAPFree S ∧
        k^n ≤ (n+1)^k * S.ncard := by
  sorry

/-- Slicing before sampling gives a linear loss in the dimension. -/
theorem finite_grid_transfer {m d q : ℕ} [NeZero m] {E : Set (Torus d)}
    (hc : q.Coprime m) (he : MeasurableSet E) (h : Lifts q E) (n : ℕ) :
    ∃ S : Set (Fin (n*d) → ZMod m), S.Finite ∧ ThreeAPFree S ∧
      ((m:ℝ)^d * volume.real E)^n ≤ (1 + (n:ℝ)*d*m^2) * S.ncard := by
  sorry

/-- The grid comparison for reducible sets and the dimension-independent half bound. -/
theorem reducible_bounds {d : ℕ} (hd : 0 < d) {E : Set (Torus d)}
    (hE : MeasurableSet E) (h : Reducible E) :
    (∀ m : ℕ, Odd m → volume.real E ^ (d⁻¹ : ℝ) ≤ capacity (P m) / m) ∧
    volume.real E ^ (d⁻¹ : ℝ) ≤ liminf normalized throughPrimes ∧
    volume.real E ^ (d⁻¹ : ℝ) ≤ Jinf ∧ volume.real E ≤ 1/2 := by
  sorry

/-- Positive measure gives every sufficiently small step, and in
positive dimension it gives a progression with distinct endpoints. -/
theorem local_progressions {d : ℕ} (hd : 0 < d) {E : Set (Torus d)}
    (hE : MeasurableSet E) (hv : volume E ≠ 0) :
    (∀ᶠ h in 𝓝 (0 : Torus d), ∃ x ∈ E, h+x ∈ E ∧ -h+x ∈ E) ∧
    ∃ x ∈ E, ∃ y ∈ E, ∃ z ∈ E, x+z=y+y ∧ x≠z := by
  sorry

/-- Every measurable progression-free set on a positive-dimensional torus is null. -/
theorem null_progression_free {d : ℕ} (hd : 0 < d) {E : Set (Torus d)}
    (hE : MeasurableSet E) (h : ThreeAPFree E) : volume E = 0 := by
  sorry

/-- The prime bound and its limiting form. -/
theorem prime_upper_bounds :
    (∀ p : ℕ, p.Prime → capacity (P p) / p ≤ J p) ∧
    Tendsto J atTop (𝓝 Jinf) ∧
    cT ≤ liminf normalized throughPrimes ∧
    liminf normalized throughPrimes ≤ limsup normalized throughPrimes ∧
    limsup normalized throughPrimes ≤ Jinf ∧
    0.8414343723 ≤ Jinf ∧ Jinf < 0.8414343724 := by
  sorry

/-- The generating function version of the prime constant. -/
theorem prime_formula (p : ℕ) (hp : 1 < p) :
    J p = ⨅ s : Set.Ioo (0 : ℝ) 1,
      (1 - (s.val ^ p)) / (p * (1 - s.val) * s.val ^ (((p : ℝ) - 1) / 3)) := by
  sorry

/-- One common system of block values works for all finite ordered quotients
and for averages of torus sections ordered separately on almost every grid. -/
theorem block_upper_bounds (p d : ℕ) [Fact p.Prime] :
    ∃ v : Set (Fin d → ZMod p) → ℝ,
      Monotone v ∧ v ∅ = 0 ∧ v Set.univ = capacity (P p)^d ∧
      (∀ S a, v ((a + ·) '' S) = v S) ∧
      (∀ S, capacity (induced S) ≤ v S ∧ v S ≤ S.ncard) ∧
      (∀ (ι : Type) [Fintype ι] (B : ι → Set (Fin d → ZMod p)) (r : ι → ℕ),
        (∀ i j k, ∀ x ∈ B i, ∀ y ∈ B j, ∀ z ∈ B k, x+z=y+y →
          r i < r j ∨ r k < r j ∨ (i = j ∧ j = k)) →
        (∑ i, v (B i)) / (p : ℝ)^d ≤ (capacity (P p) / p)^d) ∧
      (∀ (ι : Type) [Fintype ι] (E : ι → Set (Torus d)), (∀ i, MeasurableSet (E i)) →
        (∀ᵐ t : Torus d ∂volume, ∃ r : ι → ℕ, ∀ i j k,
          ∀ x ∈ grid (m := p) t ⁻¹' E i, ∀ y ∈ grid t ⁻¹' E j, ∀ z ∈ grid t ⁻¹' E k,
            x+z=y+y → r i < r j ∨ r k < r j ∨ (i = j ∧ j = k)) →
        (∫ t : Torus d, (∑ i, v (grid (m := p) t ⁻¹' E i)) / (p : ℝ)^d) ≤
          (capacity (P p) / p)^d) ∧
      (capacity (P p) / p)^d ≤ J p ^ d := by
  sorry

end Shannon
end
