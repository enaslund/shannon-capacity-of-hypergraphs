module

public import Shannon.FlowerQuotient
public import Shannon.ContactLaws
public import Shannon.FlowerCube

@[expose] public section

/-!
# The six alphabets of the sunflower comparison

The product comparisons use the following names for their factors.

* `bin` and `tri` are the ordered binary and signed ternary alphabets.
* `corner` consists of the four corners of even parity.
* `shell` is the four-letter quotient on six positions.
* `line` is the three-letter segment with the exceptional point last.
* `trit` is the ternary line with its zero-sum relation.

In `SunProduct` files an exponent counts consecutive copies of a factor.
-/

namespace Shannon.Flower.Wide
open Tensor Target

def segmentCell (i : Fin 3) : Fin 3 := ![1, 2, 0] i

def segment : Model (Fin 3) :=
  ⟨fun i j k => Cube.segment (segmentCell i) (segmentCell j) (segmentCell k),
   fun _ => .inl ⟨rfl, rfl⟩⟩

inductive Kind
  | bin | tri | corner | shell | line | trit
  deriving DecidableEq, Inhabited

namespace Kind

def last : Kind → ℕ
  | .bin => 1
  | .tri | .line | .trit => 2
  | .corner | .shell => 3

abbrev size (g : Kind) := g.last + 1
abbrev Index (g : Kind) := Fin g.size

def model : (g : Kind) → Model g.Index
  | .bin => ordered
  | .tri => signed
  | .corner => Corners.evenModel
  | .shell => Cube.shell
  | .line => segment
  | .trit => ternary

/-- Exchange two letters where indicated, fixing `bin` and `trit` pointwise. -/
def turn : (g : Kind) → g.Index → g.Index
  | .bin => id
  | .tri => ![0, 2, 1]
  | .corner => ![1, 0, 2, 3]
  | .shell => ![0, 1, 3, 2]
  | .line => ![1, 0, 2]
  | .trit => id

def order (g : Kind) (flip : Bool) := if flip then g.turn else id

lemma twice (g : Kind) (f : Bool) : ∀ i, g.order f (g.order f i) = i := by
  cases g <;> cases f <;> decide

def perm (g : Kind) (f : Bool) : g.Index ≃ g.Index :=
  ⟨g.order f, g.order f, g.twice f, g.twice f⟩

lemma automorphism (g : Kind) (f : Bool) :
    ∀ i j k, g.model.H (g.order f i) (g.order f j) (g.order f k) → g.model.H i j k := by
  cases f
  · exact fun _ _ _ h => h
  cases g
  · exact fun _ _ _ h => h
  · let p : Fin 3 → Fin 3 := ![0, 2, 1]
    change ∀ i j k : Fin 3, Ak 2 (p i) (p j) (p k) → Ak 2 i j k
    unfold Ak
    unfold p
    decide
  · let p : Fin 4 → Fin 4 := ![1, 0, 2, 3]
    change ∀ i j k : Fin 4, Corners.evenRel (p i) (p j) (p k) →
        Corners.evenRel i j k
    unfold p
    decide
  · let p : Fin 4 → Fin 4 := ![0, 1, 3, 2]
    change ∀ i j k : Fin 4, Cube.shellRel (p i) (p j) (p k) →
        Cube.shellRel i j k
    unfold Cube.shellRel
    unfold p
    decide +kernel
  · change ∀ i j k : Fin 3, segment.H (turn .line i) (turn .line j) (turn .line k) →
        segment.H i j k
    simp only [segment, Cube.segment]
    decide
  · exact fun _ _ _ h => h

variable {T : Graph} {g : Kind} {V : Global T}

private lemma one_way (V : Global T) (g : Kind) (f : Bool) (x : g.Index → ℝ) :
    g.model.price V x ≤ g.model.price V (x ∘ g.order f) := by
  by_cases h : ∃ i, 0 < x i
  · have h' : ∃ i, 0 < (x ∘ g.order f) i := by
      obtain ⟨i, hi⟩ := h
      exact ⟨g.order f i, by simpa only [Function.comp_apply, g.twice] using hi⟩
    rw [g.model.eq V h, g.model.eq V h']
    refine V.transport _ _ ⟨g.order f, g.automorphism f, ?_⟩
    intro i
    exact congrArg Real.toNNReal (congrArg x (g.twice f i))
  · rw [Model.price, dite_eq_right h]
    exact g.model.nonneg V _

lemma price_order (V : Global T) (g : Kind) (f : Bool) (x : g.Index → ℝ) :
    g.model.price V (x ∘ g.order f) = g.model.price V x := by
  apply le_antisymm _ (one_way V g f x)
  have h := one_way V g f (x ∘ g.order f)
  simpa only [Function.comp_def, g.twice] using h

lemma contact_order {p x : g.Index → ℝ} (h : Contact (g.model.price V) p x) (f : Bool) :
    Contact (g.model.price V) (p ∘ g.order f) (x ∘ g.order f) := by
  refine ⟨fun i => h.le _, fun i => h.upper _, fun i => h.zero _,
    (price_order V g f x).trans h.unit, ?_⟩
  intro y hy
  have a := h.support (y ∘ g.order f) (fun _ => hy _)
  rw [price_order, ← (g.perm f).sum_comp] at a
  simpa only [perm, Equiv.coe_fn_mk, Function.comp_apply, g.twice] using a

/-- The ternary line allows any transposition. On the other
alphabets we need at most the exchange used to orient a factor. -/
def mate : (g : Kind) → g.Index → g.Index
  | .trit => fun _ => 0
  | g => g.turn

lemma exchange (g : Kind) :
    ∀ i a b c, g.model.H a b c →
      let f := Equiv.swap i (g.mate i)
      g.model.H (f a) (f b) (f c) := by
  cases g
  · change ∀ i a b c : Fin 2, S2 a b c →
      let f := Equiv.swap i (mate .bin i)
      S2 (f a) (f b) (f c)
    unfold S2
    decide
  · change ∀ i a b c : Fin 3, Ak 2 a b c →
      let f := Equiv.swap i (mate .tri i)
      Ak 2 (f a) (f b) (f c)
    unfold Ak
    decide +kernel
  · change ∀ i a b c : Fin 4, Corners.evenRel a b c →
      let f := Equiv.swap i (mate .corner i)
      Corners.evenRel (f a) (f b) (f c)
    decide +kernel
  · change ∀ i a b c : Fin 4, Cube.shellRel a b c →
      let f := Equiv.swap i (mate .shell i)
      Cube.shellRel (f a) (f b) (f c)
    unfold Cube.shellRel
    decide +kernel
  · change ∀ i a b c : Fin 3, segment.H a b c →
      let f := Equiv.swap i (mate .line i)
      segment.H (f a) (f b) (f c)
    simp only [segment, Cube.segment]
    decide +kernel
  · change ∀ i a b c : Fin 3, C3 a b c →
      let f := Equiv.swap i (mate .trit i)
      C3 (f a) (f b) (f c)
    unfold C3
    decide +kernel

/-- A tied pair of frequencies uses a single coordinate. This follows
by testing the contact against its image under the transposition. -/
lemma tied {p x : g.Index → ℝ} (h : Contact (g.model.price V) p x)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    {i : g.Index} (e : p (g.mate i) = p i) : x (g.mate i) = x i := by
  let f := Equiv.swap i (g.mate i)
  have hf (j) : f (f j) = j := Equiv.swap_apply_self _ _ _
  have pt (j) : p (f j) = p j := by
    by_cases hj : j = i
    · simpa [f, hj] using e
    by_cases hk : j = g.mate i
    · simpa [f, hk] using e.symm
    rw [show f j = j from Equiv.swap_apply_of_ne_of_ne hj hk]
  have hx (j) := (hp j).trans_le (h.le j)
  let q := fun j => p j * x (f j) / x j
  have hy : g.model.price V (x ∘ f) ≤ g.model.price V x := by
    rw [g.model.eq V ⟨i, hx (f i)⟩, g.model.eq V ⟨i, hx i⟩]
    refine V.transport _ _ ⟨f, ?_, fun _ => rfl⟩
    change ∀ a b c : g.Index, g.model.H (f a) (f b) (f c) → g.model.H a b c
    intro a b c e
    have k : g.model.H (f (f a)) (f (f b)) (f (f c)) :=
      g.exchange i (f a) (f b) (f c) e
    rw [hf, hf, hf] at k
    exact k
  have hq : ∑ j, q j ≤ 1 := (h.support (x ∘ f) (fun j => (hx (f j)).le)).trans
    (hy.trans_eq h.unit)
  have he (z : g.Index → ℝ) : ∑ j, z (f j) = ∑ j, z j := Equiv.sum_comp f z
  let δ := fun j => q j + q (f j) - 2 * p j
  have bound : ∑ j, δ j ≤ 0 := by
    simp only [δ, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, he, hs]
    linarith only [hq]
  have formula (j) :
      δ j = p j * (x (f j) - x j) ^ 2 / (x (f j) * x j) := by
    have h₁ := hx j
    have h₃ := hx (f j)
    dsimp only [δ, q]
    rw [hf, pt]
    field_simp
    ring
  have pos (j) : 0 ≤ δ j := by
    rw [formula]
    exact div_nonneg (mul_nonneg (hp _).le (sq_nonneg _)) (mul_pos (hx _) (hx _)).le
  have hi' := (Finset.single_le_sum (fun j _ => pos j) (Finset.mem_univ i)).trans bound
  rw [formula, show f i = g.mate i from Equiv.swap_apply_left _ _] at hi'
  by_contra e'
  exact (div_pos (mul_pos (hp _) (sq_pos_of_ne_zero (sub_ne_zero.mpr e')))
    (mul_pos (hx _) (hx _))).not_ge hi'

end Kind
end Shannon.Flower.Wide

/-!
## Prices for a matching and a tagged corner in the four-position block
-/

noncomputable section
namespace Shannon.Flower.Wide
open Tensor Target

variable {T : Graph} (V : Global T)

def bridge (t w u : ℝ) :=
  let d := S V (t * w * (1 + u)) (w + 1 + t * u)
  S V d (t + u * S V w 1)

def cornerTag (t w a b c d : ℝ) :=
  let r := S V (t * w * b + t * c) (t * b + w * a * S V t 1)
  S V (w * d * S V t 1) (S V r (t * a + w * b))

end Shannon.Flower.Wide
