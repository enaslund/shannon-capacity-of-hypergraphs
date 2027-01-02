module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.Corner.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.ZMod.Basic

/-! # Corners on the torus and over prime fields -/
@[expose] public section
noncomputable section
namespace Corners
open Filter MeasureTheory Topology

abbrev Vec (d : ℕ) := Fin d → ℝ
def sumsIn {X : Type} [Add X] (A B C : Set X) : Set (X × X) := {p | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1+p.2 ∈ C}
def unitDisk (d : ℕ) := {x : Vec d | ∑ i, (x i)^2 ≤ (1:ℝ)}
def ballRatio (d : ℕ) : ℝ :=
  let D := unitDisk d
  volume.real (sumsIn D D D) / volume.real D ^ 2
abbrev Space (p n : ℕ) := Fin n → ZMod p
abbrev Torus (d : ℕ) := Fin d → UnitAddCircle
abbrev Block (d : ℕ) := Set (Torus d × Torus d)
def project (d : ℕ) : Vec d →+ Torus d where
  toFun u i := (u i : UnitAddCircle)
  map_zero' := funext fun _ => AddCircle.coe_zero (1:ℝ)
  map_add' _ _ := funext fun _ => AddCircle.coe_add (1:ℝ) _ _
def beta : ℝ := Real.sqrt 3 / 2

/-! ## Sizes, capacity and the three-player protocol -/
def groupR (G : Type*) [AddCommGroup G] : ℕ :=
  sSup {k | ∃ s : Finset (G × G), IsCornerFree (s : Set (G × G)) ∧ k = s.card}
def r (p n : ℕ) := groupR (Space p n)
def gridR (N : ℕ) : ℕ :=
  sSup {k | ∃ s : Finset (ℤ × ℤ), (∀ z ∈ s, z.1 ∈ Set.Icc 1 (N:ℤ) ∧ z.2 ∈ Set.Icc 1 (N:ℤ)) ∧
    IsCornerFree (s : Set (ℤ × ℤ)) ∧ k = s.card}
def minR (N : ℕ) : ℕ := min (gridR N) (groupR (ZMod N))
def theta (p : ℕ) : ℝ := sSup {x | ∃ n : ℕ, 0 < n ∧ x = (r p n : ℝ) ^ (n⁻¹ : ℝ)}
def ratio (p : ℕ) : ℝ := theta p / (p : ℝ)^2
def primes : Filter ℕ := atTop ⊓ 𝓟 {p | Nat.Prime p}
variable {d : ℕ}
/-- The player who sees x,y sends k bits. The other two players each send one bit
(k + 2 bits total). Agreement decides whether the sum equals N. -/
def Exactly (N k : ℕ) : Prop :=
  ∃ (send : ℤ → ℤ → Fin (2^k)) (first second : ℤ → ℤ → Fin (2^k) → Bool),
    ∀ x ∈ Set.Icc 1 (N:ℤ), ∀ y ∈ Set.Icc 1 (N:ℤ), ∀ z ∈ Set.Icc 1 (N:ℤ),
      (first y z (send x y) = true ∧ second x z (send x y) = true) ↔ x+y+z = N

/-! ## Lifting sums and lifting complete corners -/
def Lift (q : ℕ) (a : Torus d → Fin d → ℝ) : Prop :=
  Measurable a ∧ (∃ M : ℝ, ∀ x i, |a x i| ≤ M) ∧ ∀ x i, (a x i : UnitAddCircle) = q • x i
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
def FreeSteps (S : Block d) : Prop :=
  ∃ (q : ℕ) (a b : Torus d → Vec d), 0 < q ∧ Lift q a ∧ Lift q b ∧
    ∀ x y h, (x,y) ∈ S → (x+h,y) ∈ S → (x,y+h) ∈ S → a (x+h) - a x = b (y+h) - b y

def best (P : Block d → Prop) : ℝ := sSup {t | ∃ S : Block d, MeasurableSet S ∧ P S ∧ t = volume.real S}
def v (d : ℕ) := best (@Sums d)
def v₀ (d : ℕ) := best (@Common d)
def w (d : ℕ) := best (@CornersLift d)
def cSum := sSup {x | ∃ d : ℕ, 0 < d ∧ x = v d ^ (d⁻¹ : ℝ)}
def cLift := sSup {x | ∃ d : ℕ, 0 < d ∧ x = w d ^ (d⁻¹ : ℝ)}
def cFree := sSup {x | ∃ d : ℕ, 0 < d ∧ x = best (@FreeSteps d) ^ (d⁻¹ : ℝ)}

/-! ## Lattice fundamental domains -/
def gamma (K : Set (Vec d)) : ℝ := volume.real (sumsIn K K K) / volume.real K ^ 2
/-- In coordinates L the lattice is ℤᵈ. A domain contains exactly one
representative of each coset, including the boundary cosets. -/
def Fundamental (L : Vec d ≃L[ℝ] Vec d) (K : Set (Vec d)) : Prop :=
  MeasurableSet K ∧ (∃ M : ℝ, ∀ u ∈ K, ‖u‖ ≤ M) ∧ Set.BijOn (fun u => project d (L u)) K Set.univ
def Tiles (K : Set (Vec d)) : Prop := ∃ L, Fundamental L K
def alpha (d : ℕ) : ℝ := sSup {t | ∃ K : Set (Vec d), Tiles K ∧ volume K = 1 ∧ t = gamma K ^ (d⁻¹ : ℝ)}

/-! ## Colorings and discrete laws -/
open scoped Classical in
def allowedFraction {A : Type} {m : ℕ} [NeZero m]
    (C : Fin 3 → ZMod m → A) (ok : A → A → A → Prop) : ℝ :=
  ((Finset.univ.filter (fun z : ZMod m × ZMod m =>
    ok (C 0 z.1) (C 1 z.2) (C 2 (z.1 + z.2)))).card : ℝ) / (m:ℝ)^2

section Entropy
variable {I U V : Type}
open scoped Classical in
def atomMass (P : I → ℝ) (X : I → U) (x : U) := ∑' i, if X i = x then P i else 0
def conditional (P : I → ℝ) (Y : I → V) (X : I → U) (i : I) :=
  atomMass P (fun j => (X j,Y j)) (X i,Y i) / atomMass P X (X i)
def entropy (P : I → ℝ) := ∑' i, -P i * Real.log (P i)
def condEntropy (P : I → ℝ) (Y : I → V) (X : I → U) := ∑' i, -P i * Real.log (conditional P Y X i)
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

/-! ## Integer formulations -/
open scoped Classical in
def HasDensity (A : Set (ℤ × ℤ)) (b : ℝ) : Prop :=
  Tendsto (fun m : ℕ =>
    let I := Finset.Icc (-(m:ℤ)) (m:ℤ)
    (((I ×ˢ I).filter (· ∈ A)).card : ℝ) / (2*m+1)^2) atTop (𝓝 b)
def IntLift (θ : Torus d) (f : ℤ → Fin d → ℝ) : Prop :=
  (∃ M : ℝ, ∀ j i, |f j i| ≤ M) ∧ ∀ j i, (f j i : UnitAddCircle) = j • θ i
def IntSums (θ : Torus d) (_ : ℝ) (A : Set (ℤ × ℤ)) : Prop :=
  ∃ f g h, IntLift θ f ∧ IntLift θ g ∧ IntLift θ h ∧ ∀ r s, (r,s) ∈ A → f r + g s = h (r+s)
def IntSteps (θ : Torus d) (δ : ℝ) (A : Set (ℤ × ℤ)) : Prop :=
  ∀ r s j, (r,s) ∈ A → (r+j,s) ∈ A → (r,s+j) ∈ A → ‖j • θ‖ < δ
def intRates (P : ∀ {d : ℕ}, Torus d → ℝ → Set (ℤ × ℤ) → Prop) : Set ℝ :=
  {l | l ∈ Set.Icc (0:ℝ) 1 ∧ ∀ δ : ℝ, 0 < δ → δ < l → ∀ᶠ d : ℕ in atTop,
    ∃ (θ : Torus d) (A : Set (ℤ × ℤ)) (b : ℝ), DenseRange (fun j : ℤ => j • θ) ∧
      HasDensity A b ∧ (l-δ)^d ≤ b ∧ P θ δ A}

/-! ## Prime comparison and the order of limits (Theorem 4 and Remark 11) -/
theorem capacity_limit (p : ℕ) (hp : Nat.Prime p) :
    Tendsto (fun n : ℕ => (r p n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (theta p)) := sorry
theorem transfer {p q d : ℕ} (hp : 0 < p) (hc : q.Coprime p)
    {S : Block d} (hS : MeasurableSet S) (h : Steps q S) (k : ℕ) :
    (p:ℝ)^(2*(k*d)) * volume.real S ^ k / (1 + (↑(k*d):ℝ) * (p:ℝ)^2) ≤ r p (k*d) := sorry
theorem comparison : cSum ≤ cLift ∧ cLift ≤ liminf ratio primes ∧
    liminf ratio primes ≤ limsup ratio primes ∧ limsup ratio primes ≤ 1 := sorry
theorem order_of_limits :
    (∀ n : ℕ, 0 < n → Tendsto (fun p : ℕ => (r p n : ℝ) ^ (n⁻¹ : ℝ) / (p:ℝ)^2) primes (𝓝 0)) ∧
    Tendsto (fun p : ℕ => (r p 1:ℝ) / (p:ℝ)^2) primes (𝓝 0) ∧
    ∀ n : ℕ, 2 ≤ n → Tendsto (fun p : ℕ => (r p n:ℝ) / (p:ℝ)^2) primes atTop := sorry

/-! ## The two lifting rates (Theorem 2) -/
theorem block_products (d e : ℕ) :
    v₀ d * v₀ e ≤ v₀ (d+e) ∧ v d * v e ≤ v (d+e) ∧ w d * w e ≤ w (d+e) := sorry
theorem corner_lifting : Tendsto (fun d : ℕ => w d ^ (d⁻¹ : ℝ)) atTop (𝓝 cLift) := sorry
theorem sum_lifting : cSum = Real.sqrt 3 / 2 ∧
    Tendsto (fun d : ℕ => v d ^ (d⁻¹ : ℝ)) atTop (𝓝 (Real.sqrt 3 / 2)) ∧
    Tendsto (fun d : ℕ => v₀ d ^ (d⁻¹ : ℝ)) atTop (𝓝 (Real.sqrt 3 / 2)) := sorry
theorem lattice_rate : (∀ d : ℕ, 0 < d → alpha d = v₀ d ^ (d⁻¹ : ℝ)) ∧
    Tendsto alpha atTop (𝓝 (Real.sqrt 3 / 2)) := sorry

/-! ## Sums in fundamental domains (Section 2) -/
theorem change_of_basis {d : ℕ} (L : Vec d ≃L[ℝ] Vec d) (K : Set (Vec d)) :
    gamma (L '' K) = gamma K := sorry
theorem section_probability {d : ℕ} {a b c : Torus d → Vec d}
    (ha : Lift 1 a) (hb : Lift 1 b) (hc : Lift 1 c) :
    volume {z : Torus d × Torus d | a z.1 + b z.2 = c (z.1+z.2)} =
      volume (sumsIn (Set.range a) (Set.range b) (Set.range c)) := sorry
theorem domain_probability {d : ℕ} {L : Vec d ≃L[ℝ] Vec d} {A B C : Set (Vec d)}
    (hA : Fundamental L A) (hB : Fundamental L B) (hC : Fundamental L C) :
    ∃ a b c : Torus d → Vec d, Lift 1 a ∧ Lift 1 b ∧ Lift 1 c ∧
      Set.range a = L '' A ∧ Set.range b = L '' B ∧ Set.range c = L '' C ∧
      volume.real {z : Torus d × Torus d | a z.1 + b z.2 = c (z.1+z.2)} =
        volume.real (sumsIn A B C) / volume.real A ^ 2 := sorry

theorem unbounded_lifts {d q : ℕ} {a b c : Torus d → Vec d} {S : Block d}
    (hq : 0 < q) (hm : MeasurableSet S) (ma : Measurable a) (mb : Measurable b) (mc : Measurable c)
    (ha : ∀ x i, (a x i : UnitAddCircle) = q • x i)
    (hb : ∀ x i, (b x i : UnitAddCircle) = q • x i)
    (hc : ∀ x i, (c x i : UnitAddCircle) = q • x i)
    (e : ∀ x y, (x,y) ∈ S → a x + b y = c (x+y)) : volume.real S ≤ v d := sorry
theorem unbounded_common {d : ℕ} {a : Torus d → Vec d} {S : Block d}
    (hm : MeasurableSet S) (ma : Measurable a) (ha : ∀ x i, (a x i : UnitAddCircle) = x i)
    (e : ∀ x y, (x,y) ∈ S → a x + a y = a (x+y)) : volume.real S ≤ v₀ d := sorry

theorem hexagon :
    let K := {x : Vec 2 | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 + x 1| ≤ 1}
    let H := {x : Vec 2 | x 0 ∈ Set.Ico (-1) 1 ∧ x 1 ∈ Set.Ico (-1) 1 ∧ x 0+x 1 ∈ Set.Ico (-1) 1}
    volume.real K = 3 ∧ gamma K = 7/12 ∧ H =ᵐ[volume] K ∧ Tiles H ∧
    Set.BijOn (fun x => project 2 ![x 0,(x 0-x 1)/3]) H Set.univ ∧
    gamma H = 7/12 ∧ (3/4:ℝ)^2 < 7/12 ∧ 7/12 ≤ v₀ 2 := sorry

/-! ## Comparison with the ball (Lemmas 5 and 7, Proposition 6) -/
theorem ball_comparison {d : ℕ} (hd : 0 < d) {A B C : Set (Vec d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (fA : volume A ≠ ⊤) (fB : volume B ≠ ⊤) (fC : volume C ≠ ⊤) :
    volume.real (sumsIn A B C) ≤ ballRatio d *
      (volume.real A * volume.real B * volume.real C)^(2/3:ℝ) := sorry
theorem ball_formula (n : ℕ) :
    ballRatio (n+1) = 3 * volume.real (unitDisk n) / volume.real (unitDisk (n+1)) *
      ∫ t in (1/2:ℝ)..1, (Real.sqrt (1-t^2))^n := sorry
theorem ball_ceiling (d : ℕ) (hd : 0 < d) : v d ≤ ballRatio d ∧ ballRatio d ≤ beta^d := sorry
theorem sum_bounds (d : ℕ) (hd : 2 ≤ d) :
    beta^d / (4 * Real.sqrt d) ≤ ballRatio d ∧ ballRatio d ≤ 6 * beta^d / Real.sqrt d ∧
    ballRatio d / 256 ≤ v₀ d ∧ v₀ d ≤ v d := sorry

/-! ## Two lattices and a thin layer (Proposition 8 and Lemma 9) -/
theorem selector {G : Type*} [AddCommGroup G] [Fintype G] {d : ℕ} (hd : 2 ≤ d)
    {s : Fin d → G} (hs : AddSubgroup.closure (Set.range s) = ⊤) :
    ∃ (L : Vec d ≃L[ℝ] Vec d) (j : G →+ Torus d) (E : Set (Vec d)),
      let f := (project d).comp L.toLinearEquiv.toLinearMap.toAddMonoidHom
      let Γ := j.range.comap f
      Function.Injective j ∧ Nonempty (Γ ⧸ (f.comp Γ.subtype).ker ≃+ G) ∧
      volume.real (L ⁻¹' Set.univ.pi fun _ => Set.Ico 0 1) = 8 * volume.real (unitDisk d) ∧
      (∀ g u, project d (L u) = j g → u ≠ 0 →
        (Fintype.card G:ℝ)^(-1 / (d:ℝ)) < Real.sqrt (∑ i, (u i)^2)) ∧
      MeasurableSet E ∧ Set.InjOn (fun u => project d (L u)) E ∧
      (∀ u ∈ E, (∑ i, (u i)^2) ∈ Set.Icc (Real.exp (-6/d)) 1) ∧
      volume.real (unitDisk d) ^ 2 * ballRatio d / 4 ≤ volume.real (sumsIn E E E) := sorry

theorem short_layer {d : ℕ} {a b : Torus d → Vec d} {S : Block d}
    (ha : Measurable a) (hb : Measurable b) (hm : MeasurableSet S)
    (step : ∀ x y t, (x,y) ∈ S → (x+t,y) ∈ S → (x,y+t) ∈ S → a (x+t) - a x = b (y+t) - b y)
    {B L η : ℝ} (hl : 0 ≤ L) (hη : 0 < η)
    (bound : ∀ z ∈ S, (∑ i, (a z.1 i - b z.2 i)^2) ∈ Set.Icc B (B+L)) :
    ∃ K ⊆ S, MeasurableSet K ∧ volume.real S / (1 + L/η^2) ≤ volume.real K ∧
      ∀ x y t, (x,y) ∈ K → (x+t,y) ∈ K → (x,y+t) ∈ K →
        Real.sqrt (∑ i, (a (x+t) i - a x i)^2) < η := sorry

/-! ## Comparing the lifting conditions (Section 5) -/
theorem free_lifts : cFree = cLift := sorry
theorem two_vertices {d q : ℕ} {a b : Torus d → Vec d} {S : Block d}
    (hm : MeasurableSet S) (ha : Lift q a) (hb : Lift q b)
    (e : ∀ x y h, (x+h,y) ∈ S → (x,y+h) ∈ S → a (x+h) + b y = a x + b (y+h)) :
    ∃ (c : Torus d → Vec d) (T : Block d), Lift q c ∧ MeasurableSet T ∧ T ⊆ S ∧
      volume T = volume S ∧ ∀ x y, (x,y) ∈ T → a x + b y = c (x+y) := sorry
theorem dimension_one : v₀ 1 = 3/4 ∧ v 1 = 3/4 ∧ w 1 = 3/4 := sorry
theorem different_conditions :
    let S : Block 1 := {z | rep (z.1 0) ∈ Set.Ioo 0 (3/4:ℝ) ∧
      rep (z.2 0) ∈ Set.Ioo 0 (3/4:ℝ) ∧ |rep (z.1 0)-rep (z.2 0)| < 1/8}
    MeasurableSet S ∧ Steps 1 S ∧ ¬ Sums S := sorry

/-! ## Finite groups, grids and communication (Theorem 3, Corollary 10, Proposition 12) -/
theorem finite_group {G : Type*} [AddCommGroup G] [Fintype G] {d : ℕ} (hd : 2 ≤ d)
    {s : Fin d → G} (hs : AddSubgroup.closure (Set.range s) = ⊤) :
    (Fintype.card G:ℝ)^2 * beta^d * Real.sqrt d /
      (1024 * (d + 30*(Fintype.card G:ℝ)^(2/(d:ℝ)))) ≤ groupR G := sorry
theorem finite_dimension (p n : ℕ) (hp : 0 < p) (hn : 2 ≤ n) :
    (p:ℝ)^(2*n) * beta^n * Real.sqrt n / (1024 * (n + 30*(p:ℝ)^2)) ≤ r p n := sorry

theorem behrend : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
      c * (N:ℝ)^2 * Real.logb 2 N ^ (1/4:ℝ) *
        (2:ℝ)^(-(2 * Real.sqrt (2 * Real.logb 2 (1/beta))) * Real.sqrt (Real.logb 2 N)) ≤ minR N := sorry
theorem communication : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → ∃ k : ℕ, Exactly N k ∧
      (k:ℝ) + 2 ≤ 2 * Real.sqrt (2 * Real.logb 2 (1/beta)) * Real.sqrt (Real.logb 2 N) +
        3/4 * Real.logb 2 (Real.logb 2 N) + C := sorry
theorem grid_exponent :
    limsup (fun N : ℕ => Real.logb 2 ((N:ℝ)^2 / minR N) / Real.sqrt (Real.logb 2 N)) atTop ≤
      2 * Real.sqrt (2 * Real.logb 2 (1/cLift)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      Real.logb 2 ((N:ℝ)^2 / minR N) / Real.sqrt (Real.logb 2 N) ≤
        2 * Real.sqrt (2 * Real.logb 2 (1/cLift)) + ε := sorry

/-! ## Label costs and Gaussian trial weights (Lemmas 17 and 18) -/
theorem two_stages {I : Type} {p k : ℕ} (hp : 0 < p) (hk : 0 < k)
    (P : I → ℝ) (hn : ∀ i, 0 ≤ P i) (hs : HasSum P 1)
    (he : Summable (fun i => -P i * Real.log (P i)))
    (T : Fin 3 → I → Fin k → ℤ) (L : Fin 3 → I → ℤ)
    (ht : ∀ i, T 0 i + T 1 i + T 2 i = 0) (hl : ∀ i, L 0 i + L 1 i + L 2 i = 0)
    (hi : Function.Injective (fun i l => T l i)) :
    let X (l : Fin 3) (i : I) (j : Fin k) := (T l i j : ZMod p)
    entropy P - 2 * maxAxis (fun l => condEntropy P (L l) (X l)) -
      2 * maxAxis (fun l => condEntropy P (T l) (fun i => (X l i,fun a => L a i))) ≤
        k * Real.log (theta p) := sorry
theorem residue_cost {I : Type} {p : ℕ} (hp : 0 < p) (P : ℕ → I → ℝ) (W : ℕ → Fin 3 → I → ℤ)
    (h : ∀ᶠ m in primes, (∀ i, 0 ≤ P m i) ∧ HasSum (P m) 1 ∧
      Summable (fun i => -P m i * Real.log (P m i)) ∧
      (∀ i, W m 0 i + W m 1 i + W m 2 i = 0) ∧ Function.Injective (fun i l => W m l i)) :
    liminf (fun m => residueRate p m (P m) (W m)) primes ≤ Real.log (theta p) := sorry

theorem trial_weights {p : ℕ} (hp : 0 < p) {v M : ℝ} (hv : 0 < v)
    (r : ℝ → ℝ → ℝ) (hm : AEMeasurable (Function.uncurry r))
    (hn : ∀ t a, 0 ≤ r t a) (hb : ∀ t a, r t a ≤ M) (hper : ∀ t a (k : ℤ), r t (a+k) = r t a)
    (he : ∀ t ∈ Set.Ico (0:ℝ) p, ∀ a,
      ∑' k : ℤ, gaussian v (t+p*k) * r (t+p*k) a = ∑' k : ℤ, gaussian v (t+p*k)) :
    let F := fun z : ℝ × ℝ =>
      let u := -(z.1+z.2)
      (gaussian v z.1 * r z.1 z.2 * (gaussian v z.2 * r z.2 u) * (gaussian v u * r u z.1)) ^ (2/3:ℝ)
    Integrable F ∧ (∫ z, F z) ≤ ratio p := sorry

/-! ## Strict improvement for each prime (Proposition 16 and Theorem 4) -/
theorem odd_gain (p : ℕ) (hp : Odd p) (v : ℝ) (hv : 0 < v) :
    let g := 4 * Real.exp (-3*Real.pi^2*v) * (∫ t in (p:ℝ)/2..p, gaussian v t)
    0 < g ∧ g ≤ Real.log (ratio p / beta) ∧ beta < ratio p := sorry
theorem strict_gain (p : ℕ) (hp : Nat.Prime p) : beta < ratio p := sorry
theorem binary_gain : (693:ℝ)/200 < theta 2 := sorry
theorem large_prime_gain (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ (p : ℕ) in primes, beta + (6 * Real.sqrt 3 / (6:ℝ)^(1/4:ℝ) - ε) *
      Real.exp (-(Real.pi*Real.sqrt (3/2))*p) / Real.sqrt (p:ℝ) ≤ ratio p := sorry

/-! ## Transfer of three colorings and the two integer rates (Lemma 15 and Theorem 14) -/
theorem transfer_colors {A : Type} [Fintype A] {d : ℕ} {m : ℕ → ℕ} [∀ n, NeZero (m n)]
    {π : ∀ n, ZMod (m n) →+ Torus d} (hw : ∀ f : Torus d → ℝ, Continuous f →
      Tendsto (fun n => (∑ x, f (π n x)) / (m n:ℝ)) atTop (𝓝 (∫ x, f x)))
    (C : ∀ n, Fin 3 → ZMod (m n) → A) (ok : A → A → A → Prop)
    (D : Fin 3 → A → Set (Torus d)) (hc : ∀ i a, IsClosed (D i a))
    (hD : ∀ n i z, π n z ∈ D i (C n i z))
    {b : ℝ} (hb : ∀ n, b ≤ allowedFraction (C n) ok) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (ξ ζ : Torus d) (F : Fin 3 → Torus d → A) (S : Block d),
      0 < q ∧ (∀ i a, MeasurableSet {x | F i x = a}) ∧ MeasurableSet S ∧ b-ε ≤ volume.real S ∧
      ∀ x y, (x,y) ∈ S → ok (F 0 x) (F 1 y) (F 2 (x+y)) ∧
        ξ + q • x ∈ D 0 (F 0 x) ∧ ζ + q • y ∈ D 1 (F 1 y) ∧
        ξ + ζ + q • (x+y) ∈ D 2 (F 2 (x+y)) := sorry
theorem integer_sum_lifting : IsGreatest (intRates @IntSums) cSum := sorry
theorem integer_corner_lifting : IsGreatest (intRates @IntSteps) cLift := sorry

end Corners
