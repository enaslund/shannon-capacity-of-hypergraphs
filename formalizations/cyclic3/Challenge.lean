module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The cyclic sunflower hypergraph

A weak triple is constant or has sum 1 modulo 3. In a product this
condition is tested at every position, including for readings with
a repeated word. The capacity is the supremum of finite code rates.

The principal theorem is `cyclic3_record`. All decimals are exact.
-/

@[expose] public section
noncomputable section
namespace Shannon
open Filter Topology
open scoped NNReal

/-- The triples that can be read in one coordinate. -/
abbrev Weak (α : Type) := α → α → α → Prop

variable {α ι : Type} {n : ℕ}

/-- Every coordinatewise weak reading has constant indices. -/
def IsCode (H : Weak α) (w : ι → Fin n → α) : Prop :=
  ∀ i j k, (∀ t, H (w i t) (w j t) (w k t)) → i = j ∧ j = k

/-- All positive block lengths are allowed. -/
def rates (H : Weak α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (Fintype.card ι : ℝ) ^ (n⁻¹ : ℝ)}

def capacity (H : Weak α) : ℝ := sSup (rates H)

/-- In addition to diagonals, the permutations of 001, 112 and 220 are weak. -/
def Cyclic3 : Weak (Fin 3) := fun a b c => (a = b ∧ b = c) ∨ (a + b + c).val = 1

def sizes (H : Weak α) (n : ℕ) : Set ℕ :=
  {k | ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α), IsCode H w ∧ Fintype.card ι = k}

/-- Maximum code size in dimension n. -/
def alpha (H : Weak α) (n : ℕ) := sSup (sizes H n)

/-- The strict lower bound from the integer certificate. -/
theorem cyclic3_record : (1902864213689987 : ℝ) / 10^15 < capacity Cyclic3 := sorry

/-- Combining the two equal sign frequencies sharpens the same certificate. -/
theorem cyclic3_sharpened : (1902864213691959 : ℝ) / 10^15 < capacity Cyclic3 := sorry

/-- The supremum is also the limiting rate of the largest codes. -/
theorem cyclic3_growth :
    Tendsto (fun n : ℕ => (alpha Cyclic3 n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (capacity Cyclic3)) := sorry

/-- Codes beating the stated bound in every sufficiently large dimension. -/
theorem large_cyclic3_codes :
    ∀ᶠ n : ℕ in atTop, ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → Fin 3),
      IsCode Cyclic3 w ∧ ((1902864213689987 : ℝ) / 10^15)^n < Fintype.card ι := sorry

/-- The length-two code is 02, 11, 20. -/
theorem cyclic3_short_code : IsCode Cyclic3 (fun i : Fin 3 => ![i,2-i]) := sorry

/-- The elementary rate. -/
theorem cyclic3_sqrt : Real.sqrt 3 ≤ capacity Cyclic3 := sorry

/-- The three-arm construction with two label coordinates. -/
theorem cyclic3_cube_root : (6 : ℝ) ^ (1/3 : ℝ) ≤ capacity Cyclic3 := sorry

/-- The explicit radical and its strict decimal estimate. -/
theorem cyclic3_radical :
    1.8663267 < (9 + 18 * Real.sqrt (2 + Real.sqrt 2)) ^ (1/6 : ℝ) ∧
    (9 + 18 * Real.sqrt (2 + Real.sqrt 2)) ^ (1/6 : ℝ) ≤ capacity Cyclic3 := sorry

/-! ## The four-coordinate family -/

namespace Family

abbrev Digit := Fin 3
abbrev Word := Fin 4 → Digit

/-- The six ordered pairs (i,j) with i ≠ j. -/
def edge : Fin 6 → Digit × Digit := ![(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]

inductive Cell
  | o (i : Digit)
  | x (i : Digit)
  | y (i : Digit)
  | z (e : Fin 6)
  deriving DecidableEq, Fintype

def word : Cell → Word
  | .o i => ![i,-i,i,-i]
  | .x i => ![i-1,-i,i,-i-1]
  | .y i => ![i,-i-1,i-1,-i]
  | .z e => let (i,j) := edge e; ![j,-i,i,-j]

def shift (a : Digit) (c : Cell) : Word := fun l => word c l + a

def family (a : Digit) : Finset Word := Finset.univ.image (shift a)

/-- One representative of each proper triple, including both orders
of the x and y entries when the third entry is z. -/
def proper : Cell → Cell → Cell → Bool
  | .o i, .x j, .x k | .o i, .y j, .y k => i == j && j == k
  | .x i, .z e, .z f => e == f && i == (edge e).1
  | .y j, .z e, .z f => e == f && j == (edge e).2
  | .x i, .y j, .z e | .y j, .x i, .z e => (i,j) == edge e
  | _, _, _ => false

def weak (a b c : Cell) : Bool :=
  (a == b && b == c) || proper a b c || proper b c a || proper c a b

end Family

/-- All three translates have fifteen distinct words. -/
theorem cyclic3_family_card (a : Fin 3) : (Family.family a).card = 15 := sorry

/-- The list of readings inside the untranslated family is exact. -/
theorem cyclic3_family_triples (i j k : Family.Cell) :
    (∀ l, Cyclic3 (Family.word i l) (Family.word j l) (Family.word k l)) ↔
    Family.weak i j k = true := sorry

/-- Every transversal has a coordinate that is not weak. -/
theorem cyclic3_no_transversal :
    ∀ x ∈ Family.family 0, ∀ y ∈ Family.family 1, ∀ z ∈ Family.family 2,
      ¬ ∀ l, Cyclic3 (x l) (y l) (z l) := sorry

/-! ## Weighted alphabets and prices -/

/-- A zero in a weak triple forces the other two entries to agree. -/
def Ak (k : ℕ) : Weak (Fin (k + 1)) := fun a b c =>
  (a = b ∧ b = c) ∨ (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0) ∨
  (a = 0 ∧ b = c) ∨ (b = 0 ∧ a = c) ∨ (c = 0 ∧ a = b)

/-- A finite reflexive ternary relation with nonnegative letter weights. -/
structure Weighted where
  Letter : Type
  [finite : Fintype Letter]
  H : Weak Letter
  diag : ∀ x, H x x x
  mass : Letter → ℝ≥0

attribute [instance] Weighted.finite

namespace Weighted

def prod (X Y : Weighted) : Weighted where
  Letter := X.Letter × Y.Letter
  H x y z := X.H x.1 y.1 z.1 ∧ Y.H x.2 y.2 z.2
  diag _ := ⟨X.diag _, Y.diag _⟩
  mass x := X.mass x.1 * Y.mass x.2

/-- Disjoint union has no mixed triples. -/
def sum (X Y : Weighted) : Weighted where
  Letter := X.Letter ⊕ Y.Letter
  H
    | .inl x, .inl y, .inl z => X.H x y z
    | .inr x, .inr y, .inr z => Y.H x y z
    | _, _, _ => False
  diag
    | .inl x => X.diag x
    | .inr x => Y.diag x
  mass := Sum.elim X.mass Y.mass

/-- A word's weight is the product of its letter weights. -/
def rates (G : Weighted) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → G.Letter),
    IsCode G.H w ∧ r = (∑ i, ∏ j, (G.mass (w i j) : ℝ)) ^ (n⁻¹ : ℝ)}

def capacity (G : Weighted) : ℝ := sSup G.rates

end Weighted

/-- Blocks can overlap. Every assignment of a weak triple to three blocks
must give weak labels. Each individual block reflects weak triples. -/
structure Projection (P Q : Weighted) (B : Q.Letter → Weighted) where
  map : ∀ i, (B i).Letter → P.Letter
  projects : ∀ i j k x y z, P.H (map i x) (map j y) (map k z) → Q.H i j k
  within : ∀ i x y z, P.H (map i x) (map i y) (map i z) → (B i).H x y z
  weights : ∀ i x, P.mass (map i x) = (B i).mass x

/-- A common valuation, including the block inequality for empty blocks
and zero weights. -/
structure Valuation where
  val : Weighted → ℝ
  nonneg : ∀ G, 0 ≤ val G
  upper : ∀ G, val G ≤ ∑ x, (G.mass x : ℝ)
  dominates : ∀ G, G.capacity ≤ val G
  multiply : ∀ G H, val (G.prod H) = val G * val H
  additive : ∀ G H, val (G.sum H) = val G + val H
  quotient : ∀ {P Q : Weighted} {B : Q.Letter → Weighted}, Projection P Q B →
    (∀ i, (Q.mass i : ℝ) ≤ val (B i)) → val Q ≤ val P

def Weighted.atom (r : ℝ≥0) : Weighted := ⟨Unit, fun _ _ _ => True, fun _ => trivial, fun _ => r⟩

structure Model (α : Type) where
  H : Weak α
  diag : ∀ x, H x x x

variable [Fintype α]

def Model.graph (M : Model α) (w : α → ℝ) : Weighted :=
  ⟨α, M.H, M.diag, fun i => (w i).toNNReal⟩

def Model.price (M : Model α) (V : Valuation) (w : α → ℝ) : ℝ :=
  V.val (M.graph w)

def Model.unit (M : Model α) (V : Valuation) := M.price V (fun _ => 1)

/-- A simultaneous valuation exact at any specified weighted alphabet.
Its prices are normalized, positively homogeneous, monotone and convex. -/
theorem valuation_lemma (G : Weighted) :
    ∃ V : Valuation, V.val G = G.capacity ∧
      (∀ r : ℝ≥0, V.val (Weighted.atom r) = r) ∧
      ∀ (ι : Type) [Fintype ι] (M : Model ι),
        (∀ (w : ι → ℝ) (a : ℝ), 0 ≤ a → M.price V (fun i => a * w i) = a * M.price V w) ∧
        ∀ (w u v : ι → ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b →
          (∀ i, w i ≤ a * u i + b * v i) → M.price V w ≤ a * M.price V u + b * M.price V v := sorry

/-- A singleton of weight a plays the role of the center.
In B the second letter is the doubled one. -/
def arms (k : ℕ) : Model (Fin (k+1)) := ⟨Ak k, fun _ => .inl ⟨rfl,rfl⟩⟩

namespace Valuation

variable (V : Valuation)

def A (a b c : ℝ) := (arms 2).price V ![a,b,c]
def F (a b : ℝ) := V.A a b b
def B (a b : ℝ) := (arms 1).price V ![a,b]
def three (a b : ℝ) := (arms 3).price V ![a,b,b,b]

/-- Infima of forward secants at the two endpoints. -/
def lam := sInf {r | ∃ t : ℝ, 0 < t ∧ r = (V.B 1 t - 1) / t}
def sig := sInf {r | ∃ t : ℝ, 0 < t ∧ r = (V.F t 1 - 1) / t}

end Valuation

/-- Three equal arms together with their center cost exactly a + b. -/
theorem three_arm_identity (V : Valuation) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    V.three a b = a + b := sorry

/-- Both endpoint slopes are right derivatives. Their product is at least one half. -/
theorem slope_inequality (V : Valuation) :
    HasDerivWithinAt (V.B 1) V.lam (Set.Ioi 0) 0 ∧
    HasDerivWithinAt (fun t => V.F t 1) V.sig (Set.Ioi 0) 0 ∧
    V.lam ∈ Set.Icc (1/2) 1 ∧ V.sig ∈ Set.Icc (1/2) 1 ∧ 1/2 ≤ V.lam * V.sig := sorry

/-- The binary face and three supporting forms of the signed price. -/
theorem arm_support (V : Valuation) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    V.B a b = V.A a b 0 ∧ a + V.lam*b ≤ V.A a b c ∧ a + V.lam*c ≤ V.A a b c ∧
    V.sig*a + (b+c)/2 ≤ V.A a b c := sorry

/-- The no-rainbow relation P. -/
def repeatModel : Model (Fin 3) :=
  ⟨fun x y z => x = y ∨ y = z ∨ z = x, fun _ => .inl rfl⟩

def cycleModel : Model (Fin 3) := ⟨Cyclic3, fun _ => .inl ⟨rfl,rfl⟩⟩

/-- The induced alphabet on the untranslated family. -/
def Family.model : Model Family.Cell where
  H a b c := ∀ l, Cyclic3 (Family.word a l) (Family.word b l) (Family.word c l)
  diag _ _ := .inl ⟨rfl,rfl⟩

def Valuation.t (V : Valuation) := cycleModel.unit V
def Valuation.p (V : Valuation) := repeatModel.unit V

/-- The two uses of the square, including the nested signed price. -/
theorem cyclic3_square_bounds (V : Valuation) :
    3 * V.p ≤ V.t^2 ∧ 3 * V.F 1 (V.F 1 2) ≤ V.t^4 ∧ 36 ≤ V.t^6 := sorry

/-- The price of the translated family with one and two label coordinates. -/
theorem cyclic3_family_prices (V : Valuation) :
    Family.model.unit V * V.p ≤ V.t^4 ∧ 3 + 6 * V.F 1 1 ≤ Family.model.unit V * V.p^2 ∧
    2 + Real.sqrt 2 ≤ V.F 1 1 ^ 2 := sorry

/-- The comparison with a single binary coordinate. -/
theorem cyclic3_one_bit (V : Valuation) (d e : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hw : V.B d e ≤ 1) :
    3 * V.F d (V.B (2*d*V.B 1 1 + e) (e*V.F 1 2)) ≤ V.t^4 := sorry

/-- A common invariant allows arbitrary mixtures of the ordinary and limiting updates. -/
theorem cyclic3_recursion (V : Valuation) :
    ∃ S : ℝ → ℝ → ℝ → Prop, S 1 (2 * V.B 1 1) (V.F 1 2) ∧
      ∀ δ y z, S δ y z →
        3 * V.F δ y ≤ V.t^4 ∧
        (∀ d e, 0 ≤ d → 0 ≤ e → V.B d e ≤ 1 →
          S (d*δ) (V.B (d*y+e*δ) (e*z)) (V.B (d*z) (e*y))) ∧
        ∀ d, 0 < d → d ≤ 1 →
          let v := (1-d^2)/2
          S (d*δ) ((1-v)*y + v*z + v*δ/V.lam) ((1-v)*z + v*y + (1-d)^2*δ/(2*V.lam)) := sorry

end Shannon
