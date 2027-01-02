module

public import Shannon.PhysicalCounts

@[expose] public section

/-! # Simultaneous prices and capacities for two intervals modulo 101 -/

namespace Shannon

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

namespace Example
noncomputable section
open Graph

def union (A B : Graph) : Graph where
  Letter := A ⊕ B
  H := disjoint A.H B.H
  diag
    | .inl x => A.diag x
    | .inr x => B.diag x

lemma union_lower (V : Valuation) (A B : Graph) :
    V.val A + V.val B ≤ V.val (union A B) := by
  let G : Bool → Graph := fun b => if b then B else A
  let f : ∀ b, G b → union A B
    | false => Sum.inl
    | true => Sum.inr
  have h : Blocks (union A B) G f (fun _ => 0) := by
    constructor
    · intro b x y z e
      cases b <;> exact e
    intro i j k x y z e
    cases i <;> cases j <;> cases k <;>
      first | exact .inr (.inr ⟨rfl,rfl⟩) | exact False.elim e
  simpa [G,add_comm] using V.quotient h

lemma lower {x y : ℝ} (h : CubePrices x y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    51.15053 < x ∧ 51.81235 < y ∧ 103.0916 < x+y ∧ 2656.89 < x*y := by
  obtain ⟨h₁,h₂,_,h₄⟩ := h
  have A : 51.15053 < x := by
    by_contra! hp
    have hc : 0 ≤ x^2 + (51.15053-43)*x + 51.15053^2 - 43*51.15053 - 298 := by
      nlinarith
    linarith [mul_nonneg (sub_nonneg.mpr hp) hc]
  have B : 51.81235 < y := by
    by_contra! hp
    have hc : 0 ≤ y^2 + (51.81235-35)*y + 51.81235^2 - 35*51.81235 - 122 := by
      nlinarith
    linarith [mul_nonneg (sub_nonneg.mpr hp) hc]
  refine ⟨A,B,?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ (sq_nonneg y)
    have h : 0 ≤ y^2 + (51.81235+43-103.0916)*y +
        51.81235^2 + (43-103.0916)*51.81235 + 134 := by nlinarith
    linarith only [h₂,mul_nonneg (sub_nonneg.mpr B.le) h]
  · apply lt_of_mul_lt_mul_right _ hy
    linarith only [h₂,mul_nonneg (sub_nonneg.mpr B.le)
      (show 0 ≤ 43*(y+51.81235) + 134 - 2656.89 by linarith)]


lemma prices (V : Valuation) : CubePrices (V.val (I 4)) (V.val (I 8)) := by
  have test {d p L c r a b m n l} (ha : a ≤ 25) (hb : b ≤ 25)
      (h : (linear d p L c r).Counts a b m n l) :=
    (linear d p L c r).payment V ha hb
      (by intro x y z e; change 2 * (2 * (y : ℤ)) ≤ 2 * x + 2 * z; omega)
      (by intro x y z e; change 2 * (50 * (y : ℤ)) ≤ 50 * x + 50 * z; omega) h
  have h := And.intro (test (by decide) (by decide) row44)
    (And.intro (test (by decide) (by decide) row48)
      (And.intro (test (by decide) (by decide) row84) (test (by decide) (by decide) row88)))
  norm_num at h
  unfold CubePrices
  rw [show V.val (I 4)^3 = V.val (I 4)*V.val (I 4)^2 by ring,
    show V.val (I 8)^3 = V.val (I 8)*V.val (I 8)^2 by ring]
  exact h

lemma example_bound (a : ZMod 101) :
    let X := capacity (induced (arc 101 59 a))
    35*X^2 + 101*X + 39697 ≤ X^3 ∧ 35*X + 865 ≤ X^2 ∧ 51.765 < X := by
  obtain ⟨W,hW⟩ := Valuation.exists_at (restrict (arc 101 59 a))
  have e : W.val (I 8) = capacity (induced (arc 101 59 a)) :=
    (segment_value W _ a).trans hW
  dsimp only
  rw [← e]
  have hs : ConvexScore clipped.first := by
    intro x y z h
    change 2*↑(y-76:ℕ) ≤ (↑(x-76:ℕ):ℤ) + ↑(z-76:ℕ)
    omega
  have h := clipped.payment W (by decide) (by decide) hs hs pooled
  have hl := (lower (prices W) (W.nonneg _) (W.nonneg _)).2.1
  norm_num at h
  exact ⟨by linarith,by nlinarith,by linarith⟩

theorem mixed_cubes (a b : ZMod 101) :
    let X := induced (arc 101 55 a)
    let Y := induced (arc 101 59 b)
    51.15053 < capacity X ∧ 51.81235 < capacity Y ∧
    103.0916 < capacity (disjoint X Y) ∧ 2656.89 < capacity (paired X Y) ∧
    (∃ x y, capacity X ≤ x ∧ capacity Y ≤ y ∧ CubePrices x y ∧
      x + y ≤ capacity (disjoint X Y)) ∧
    (∃ x y, capacity X ≤ x ∧ capacity Y ≤ y ∧ CubePrices x y ∧
      x * y = capacity (paired X Y)) := by
  let A := restrict (arc 101 55 a)
  let B := restrict (arc 101 59 b)
  have pr (V : Valuation) : CubePrices (V.val A) (V.val B) := by
    have h := prices V
    rwa [I,I,segment_value V _ a,segment_value V _ b] at h
  have lr (V : Valuation) := lower (pr V) (V.nonneg _) (V.nonneg _)
  obtain ⟨V,hV⟩ := Valuation.exists_at A
  obtain ⟨W,hW⟩ := Valuation.exists_at B
  obtain ⟨U,hU⟩ := Valuation.exists_at (union A B)
  obtain ⟨T,hT⟩ := Valuation.exists_at (A ⊠ B)
  have hu := (union_lower U A B).trans_eq hU
  have ht := (T.multiply A B).symm.trans hT
  exact ⟨(lr V).1.trans_eq hV,(lr W).2.1.trans_eq hW,
    (lr U).2.2.1.trans_le hu,(lr T).2.2.2.trans_eq ht,
    ⟨_,_,(U.bounds A).1,(U.bounds B).1,pr U,hu⟩,⟨_,_,(T.bounds A).1,(T.bounds B).1,pr T,ht⟩⟩

end
end Example
end Shannon
