module

public import Shannon.Region

@[expose] public section

/-!
# Binary products and two small quotients

A shell splits masks on six positions into four classes. A segment
has a center and two leaves. In both quotients we include the diagonals.
-/

namespace Shannon.Flower.Cube

/-- The eight nondiagonal orbits of the shell relation, encoded as
three digits in increasing order. For instance, 11 denotes 011. -/
def shellRel (a b c : Fin 4) : Prop :=
  let lo := min a.val (min b.val c.val)
  let hi := max a.val (max b.val c.val)
  let mid := a.val + b.val + c.val - lo - hi
  (a = b ∧ b = c) ∨ 100 * lo + 10 * mid + hi ∈ ([11, 22, 33, 112, 113, 123, 223, 233] : List ℕ)

/-- Three groups with proper patterns 001, 002 and 012. -/
def segment (i j k : Fin 3) : Prop :=
  (i = j ∧ j = k) ∨
  ((i = 0 ∨ j = 0 ∨ k = 0) ∧ (i = 0 ∨ (i ≠ j ∧ i ≠ k)) ∧ (j = 0 ∨ j ≠ k))

/-- Ten triples on six positions, one from each complementary pair. -/
def triples : List ℕ := [7, 11, 21, 26, 28, 38, 41, 44, 49, 50]

end Shannon.Flower.Cube

noncomputable section
namespace Shannon.Flower.Cube
open Tensor (Model Global Graph)

def shell : Model (Fin 4) := ⟨shellRel, fun _ => Or.inl ⟨rfl, rfl⟩⟩

variable {T : Graph} (V : Global T)

def shellCost (a e d : ℝ) := shell.price V ![a, e, d, d]

end Shannon.Flower.Cube

/-!
## Realizing the binary product
A zero mask on a finite set of positions gives a letter of a tensor power.
This description also works for nonconsecutive subsets of positions.
-/

noncomputable section
namespace Shannon.Flower.Cube
open Tensor Region
open scoped NNReal

variable {T : Graph} (V : Global T) (v : ℕ → ℝ)

def bit (j : ℕ) (x : Finset ℕ) : Fin 2 := if j ∈ x then 0 else 1

lemma cube (hv : ∀ j, 0 < v j) (J : Finset ℕ) :
    ∃ G : Graph, V.val G = ∏ j ∈ J, Binary.s V (v j) ∧
    ∃ f : Finset ℕ → G.val.Letter,
      (∀ x y z : Finset ℕ, x ⊆ J → y ⊆ J → z ⊆ J → G.val.H (f x) (f y) (f z) →
        ∀ j, S2 (bit j x) (bit j y) (bit j z)) ∧
      ∀ x : Finset ℕ, x ⊆ J → (G.val.mass (f x) : ℝ) = ∏ j ∈ x, v j := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨Binary.atom 1 one_pos, by simp [Binary.atom_price], fun _ => (), ?_, ?_⟩
    · intro x y z hx hy hz
      simp only [Finset.subset_empty] at hx hy hz
      simp [hx, hy, hz, bit, S2]
    · simp [Binary.atom, Weighted.atom]
  | @insert k J hk ih =>
    obtain ⟨G, hG, f, rel, mass⟩ := ih
    let B := Binary.sun (v k)
    have sub (x : Finset ℕ) (hx : x ⊆ insert k J) : x.erase k ⊆ J :=
      fun i hi => (Finset.mem_insert.mp (hx (Finset.mem_erase.mp hi).2)).resolve_left
        (Finset.mem_erase.mp hi).1
    refine ⟨Signed.product B G, ?_, fun x => (bit k x, f (x.erase k)), ?_, ?_⟩
    · rw [V.multiply B G _ rfl, hG, Finset.prod_insert hk]
      rfl
    · intro x y z hx hy hz h j
      by_cases he : j = k
      · subst j
        exact h.1
      simpa [bit, he] using rel _ _ _ (sub x hx) (sub y hy) (sub z hz) h.2 j
    · intro x hx
      change ((B.val.mass (bit k x) * G.val.mass (f (x.erase k)) : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_mul, mass _ (sub _ hx)]
      by_cases h : k ∈ x
      · rw [← Finset.mul_prod_erase x v h]
        simp [B, Binary.sun, Weighted.sun, bit, h, Real.coe_toNNReal _ (hv _).le]
      · simp [B, Binary.sun, Weighted.sun, bit, h]

end Shannon.Flower.Cube
