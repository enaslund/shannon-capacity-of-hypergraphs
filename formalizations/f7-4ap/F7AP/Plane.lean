module

public import F7AP.Markers

/-!
# The four plane alphabets

The grids are read by row, with columns and rows starting at zero.
The sentinel 99 denotes an empty cell. In the joint grid, scores below
50 belong to V and the remaining occupied cells belong to K.
-/

@[expose] public section
noncomputable section
namespace Shannon.Seven
open Space

abbrev Plane := F × F

namespace Grid

def gap : ℕ := 99

def grid (g : Array ℕ) (p : Plane) : ℕ := g[p.1.val + 7 * p.2.val]?.getD gap

def east := grid #[
  99,  4, 12,  2, 11, 10, 99,
  99, 99, 12, 99,  5,  2, 99,
   1, 99, 99,  0,  5, 10, 99,
   0, 99, 99, 99, 11, 10, 99,
   0, 99, 11,  2, 99, 99, 99,
   1, 99, 12,  1,  4, 99, 99,
  99,  5, 10,  2, 99,  9, 99]

def west := grid #[
  99, 99, 99, 99, 99, 99, 99,
  99, 17, 16, 13, 13, 11, 99,
  11, 99, 17,  0, 10, 99, 17,
   0, 99, 12,  7, 99, 16, 99,
   9, 99, 16, 99, 13, 17, 99,
   0, 99, 99, 13,  0, 12, 99,
  99, 99, 11, 10,  7, 17, 99]

def joint := grid #[
  51, 99, 64, 56, 62, 55, 99,
   6,  8,  0, 19, 20, 99, 99,
  63, 60, 99, 59, 21, 52, 99,
  26, 10, 33, 23, 60, 52, 33,
  16, 99,  4, 99, 17, 26,  6,
   3, 99, 30, 17, 16, 29, 99,
  30, 30, 25, 26, 22, 99, 99]

/-- Check all progressions by their two middle points. P can restrict the
test to progressions for which two P endpoints force two P middles. -/
def Test (f : Plane → ℕ) (P : Plane → Prop) := ∀ b c : Plane, f b ≠ gap → f c ≠ gap →
  let a := b + b - c
  let d := c + c - b
  f a ≠ gap → f d ≠ gap → (P a → P d → P b ∧ P c) →
    b = c ∨ f b + f c < f a + f d

lemma reflect {a b c d : Plane} (h : weak a b c d) :
    a = b + b - c ∧ d = c + c - b := by
  exact ⟨eq_sub_of_add_eq (Prod.ext h.1.1 h.2.1),
    eq_sub_of_add_eq ((add_comm _ _).trans (Prod.ext h.1.2 h.2.2))⟩

lemma Test.sound {f P} (h : Test f P) {a b c d : Plane} (ha : f a ≠ gap)
    (hb : f b ≠ gap) (hc : f c ≠ gap) (hd : f d ≠ gap) (e : weak a b c d)
    (g : P a → P d → P b ∧ P c) :
    (a = b ∧ b = c ∧ c = d) ∨ f b + f c < f a + f d := by
  obtain ⟨rfl, rfl⟩ := reflect e
  rcases h b c hb hc ha hd g with rfl | t
  · simp
  exact .inr t

lemma east_test : Test east (fun _ => True) := by unfold Test; decide +kernel
lemma west_test : Test west (fun _ => True) := by unfold Test; decide +kernel
lemma joint_test : Test joint (fun p => joint p < 50) := by unfold Test; decide +kernel

/-- At a mark position the fourth point, too, belongs to this alphabet. -/
abbrev allowed (p : Plane) := p = 0 ∨ east p ≠ gap ∨ west p ≠ gap
abbrev Cell := {p : Plane // allowed p}

def lift (P : Plane → Prop) : Set Cell := {a | P a.val}

def R := lift (fun p => east p ≠ gap)
def L := lift (fun p => west p ≠ gap)
def Z := lift (· = 0)

lemma paid (f : Plane → ℕ) (h : Test f (fun _ => True))
    (card : Fintype.card {a : Cell // f a.val ≠ gap} = 26) :
    Price (lift (fun p => f p ≠ gap)) 26 := by
  let I := {a : Cell // f a.val ≠ gap}
  have s : Scores (fun i : I => {i.val}) (fun i => f i.val.val) := by
    rintro i j k l _ _ _ _ rfl rfl rfl rfl e
    exact (h.sound i.property j.property k.property l.property e (by simp)).imp_left
      fun ⟨a, b, c⟩ => ⟨Subtype.ext (Subtype.ext a), Subtype.ext (Subtype.ext b),
        Subtype.ext (Subtype.ext c)⟩
  have sub (i : I) : ({i.val} : Set Cell) ⊆ lift (fun p => f p ≠ gap) :=
    Set.singleton_subset_iff.mpr i.property
  have p := Price.sum sub s (fun i => Price.single i.val)
  simpa [I, card] using p

lemma right : Price R 26 := paid east east_test (by decide +kernel)
lemma left : Price L 26 := paid west west_test (by decide +kernel)

lemma mark : Price Z 1 := by
  let z : Cell := ⟨0, Or.inl rfl⟩
  have e : Z = {z} := Set.ext fun _ => ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  rw [e]
  exact Price.single _

/-- With one endpoint zero it suffices to enumerate the first middle b.
The remaining points are b+b and (b+b)+(b+b)-b. -/
lemma at_zero (P Q : Plane → Prop) (h : ∀ b : Plane, allowed b → allowed (b + b) →
    Q ((b + b) + (b + b) - b) → ¬P b ∧ ¬P (b + b)) : Apart Z (lift P) (lift Q) := by
  intro a b c d ha hd e
  obtain ⟨u, v⟩ := reflect (a := a.val) (b := b.val) (c := c.val) (d := d.val) e
  have t : b.val + b.val = c.val := sub_eq_zero.mp (u.symm.trans ha)
  have r := h b.val b.property (t.symm ▸ c.property)
  rw [t, ← v] at r
  exact r hd

set_option synthInstance.maxSize 256 in
lemma rise : Row R L Z 26 1 :=
  .start right left mark
    (at_zero _ _ (by decide +kernel)) (at_zero _ _ (by decide +kernel))
    (at_zero _ _ (by decide +kernel)) (at_zero _ _ (by decide +kernel))

set_option synthInstance.maxSize 256 in
lemma fall : Row L R Z 26 1 :=
  .start left right mark
    (at_zero _ _ (by decide +kernel)) (at_zero _ _ (by decide +kernel))
    (at_zero _ _ (by decide +kernel)) (at_zero _ _ (by decide +kernel))

abbrev Point := {p : Plane // joint p ≠ gap}

def V : Set Plane := {p | joint p ≠ gap ∧ joint p < 50}
def K : Set Plane := {p | joint p ≠ gap ∧ ¬ joint p < 50}

/-- Using the leading point as label combines its score with any two
separated suffix alphabets. The two prices count points in V and K. -/
lemma select {α : Type} [Space α] {X Y : Set α} {x y : ℝ}
    (a : Price X x) (b : Price Y y) (sep : Apart X Y X) :
    Price ((V ×ˢ X) ∪ (K ×ˢ Y)) (26 * x + 11 * y) := by
  let S (i : Point) := {i.val} ×ˢ (if joint i.val < 50 then X else Y)
  let p (i : Point) := if joint i.val < 50 then x else y
  have price (i) : Price (S i) (p i) := by
    unfold S p
    split
    · simpa using (Price.single i.val).prod a
    · simpa using (Price.single i.val).prod b
  have sub (i) : S i ⊆ (V ×ˢ X) ∪ (K ×ˢ Y) := by
    rintro ⟨u, v⟩ ⟨rfl, h⟩
    split at h
    · exact .inl ⟨⟨i.property, by assumption⟩, h⟩
    · exact .inr ⟨⟨i.property, by assumption⟩, h⟩
  have score : Scores S (fun i => joint i.val) := by
    rintro i j k l ⟨_, u⟩ ⟨_, v⟩ ⟨_, w⟩ ⟨_, z⟩ ⟨rfl, hu⟩ ⟨rfl, hv⟩ ⟨rfl, hw⟩ ⟨rfl, hz⟩ e
    refine (joint_test.sound i.property j.property k.property l.property e.1 ?_).imp_left
      fun ⟨t, r, s⟩ => ⟨Subtype.ext t, Subtype.ext r, Subtype.ext s⟩
    intro hi hl
    rw [ite_eq_left hi] at hu
    rw [ite_eq_left hl] at hz
    obtain ⟨h1, h2⟩ := sep hu hz e.2
    constructor
    · by_contra h
      exact h1 (by rwa [ite_eq_right h] at hv)
    · by_contra h
      exact h2 (by rwa [ite_eq_right h] at hw)
  have cardV : (Finset.univ.filter (fun i : Point => joint i.val < 50)).card = 26 := by
    decide +kernel
  have cardK : (Finset.univ.filter (fun i : Point => ¬ joint i.val < 50)).card = 11 := by
    decide +kernel
  have h := Price.sum sub score price
  unfold p at h
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, cardV, cardK] at h
  simpa using h

end Grid
end Shannon.Seven
