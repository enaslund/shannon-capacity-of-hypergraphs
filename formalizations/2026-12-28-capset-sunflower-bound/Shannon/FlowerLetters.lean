module

public import Shannon.AdmCorners
public import Shannon.ContactLaws
public import Shannon.Inputs

@[expose] public section

/-!
# The five alphabets of the sunflower comparison

In addition to the ordered binary and signed ternary alphabets we
use the four corners of even parity, the four-letter quotient of
the six-site shell, and a three-letter segment. Coordinates on the
segment are ordered with the exceptional point last.
-/

namespace Shannon.Flower.Wide
open Tensor Target

def segmentCell (i : Fin 3) : Fin 3 := ![1,2,0] i

def segment : Model (Fin 3) :=
  ⟨fun i j k => Seeds.segment (segmentCell i) (segmentCell j) (segmentCell k),
   fun _ => .inl ⟨rfl,rfl⟩⟩

inductive Kind
  | bin | tri | corner | shell | line
  deriving DecidableEq, Inhabited

namespace Kind

def last : Kind → ℕ
  | .bin => 1
  | .tri | .line => 2
  | .corner | .shell => 3

abbrev size (g : Kind) := g.last+1
abbrev Index (g : Kind) := Fin g.size

def model : (g : Kind) → Model g.Index
  | .bin => ordered
  | .tri => signed
  | .corner => Adm.evenModel
  | .shell => Schedule.shell
  | .line => segment

/-- Except on the binary alphabet this exchanges two letters. -/
def turn : (g : Kind) → g.Index → g.Index
  | .bin => id
  | .tri => ![0,2,1]
  | .corner => ![1,0,2,3]
  | .shell => ![0,1,3,2]
  | .line => ![1,0,2]

def order (g : Kind) (flip : Bool) := if flip then g.turn else id

lemma twice (g : Kind) (f : Bool) : ∀ i, g.order f (g.order f i) = i := by
  cases g <;> cases f <;> decide

def perm (g : Kind) (f : Bool) : g.Index ≃ g.Index :=
  ⟨g.order f,g.order f,g.twice f,g.twice f⟩

lemma automorphism (g : Kind) (f : Bool) :
    ∀ i j k, g.model.H (g.order f i) (g.order f j) (g.order f k) → g.model.H i j k := by
  cases f
  · exact fun _ _ _ h => h
  cases g
  · exact fun _ _ _ h => h
  · let p : Fin 3 → Fin 3 := ![0,2,1]
    change ∀ i j k : Fin 3, Ak 2 (p i) (p j) (p k) → Ak 2 i j k
    unfold Ak
    unfold p
    decide
  · let p : Fin 4 → Fin 4 := ![1,0,2,3]
    change ∀ i j k : Fin 4, Adm.evenRel (p i) (p j) (p k) →
        Adm.evenRel i j k
    unfold p
    decide
  · let p : Fin 4 → Fin 4 := ![0,1,3,2]
    change ∀ i j k : Fin 4, Seeds.H (p i) (p j) (p k) →
        Seeds.H i j k
    unfold Seeds.H
    unfold p
    decide +kernel
  · change ∀ i j k : Fin 3, segment.H (turn .line i) (turn .line j) (turn .line k) →
        segment.H i j k
    simp only [segment,Seeds.segment]
    decide

variable {T : Graph} {g : Kind} {V : Global T}

private lemma one_way (V : Global T) (g : Kind) (f : Bool) (x : g.Index → ℝ) :
    g.model.price V x ≤ g.model.price V (x ∘ g.order f) := by
  by_cases h : ∃ i, 0 < x i
  · have h' : ∃ i, 0 < (x ∘ g.order f) i := by
      obtain ⟨i,hi⟩ := h
      exact ⟨g.order f i,by simpa only [Function.comp_apply,g.twice] using hi⟩
    rw [g.model.eq V h,g.model.eq V h']
    refine V.transport _ _ ⟨g.order f,g.automorphism f,?_⟩
    intro i
    exact congrArg Real.toNNReal (congrArg x (g.twice f i))
  · rw [Model.price,dite_eq_right h]
    exact g.model.nonneg V _

lemma price_order (V : Global T) (g : Kind) (f : Bool) (x : g.Index → ℝ) :
    g.model.price V (x ∘ g.order f) = g.model.price V x := by
  apply le_antisymm _ (one_way V g f x)
  have h := one_way V g f (x ∘ g.order f)
  simpa only [Function.comp_def,g.twice] using h

lemma moved_pair (g : Kind) (i : g.Index) (h : g.turn i ≠ i) :
    ∀ j, g.turn j = j ∨ j = i ∨ j = g.turn i := by
  revert i
  cases g <;> decide

lemma contact_order {p x : g.Index → ℝ} (h : Contact (g.model.price V) p x) (f : Bool) :
    Contact (g.model.price V) (p ∘ g.order f) (x ∘ g.order f) := by
  refine ⟨fun i => h.le _,fun i => h.upper _,fun i => h.zero _,
    (price_order V g f x).trans h.unit,?_⟩
  intro y hy
  have a := h.support (y ∘ g.order f) (fun _ => hy _)
  rw [price_order,← (g.perm f).sum_comp] at a
  simpa only [perm,Equiv.coe_fn_mk,Function.comp_apply,g.twice] using a

/-- A tied pair of frequencies uses a single coordinate. This follows
by testing the contact against its image under the transposition. -/
lemma tied {p x : g.Index → ℝ} (h : Contact (g.model.price V) p x)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    {i : g.Index} (e : p (g.turn i) = p i) : x (g.turn i) = x i := by
  by_cases hi : g.turn i = i
  · rw [hi]
  have h₂ (j : g.Index) : g.turn (g.turn j) = j := g.twice true j
  have pt (j) : p (g.turn j) = p j := by
    rcases g.moved_pair i hi j with h|rfl|rfl
    · rw [h]
    · exact e
    · rw [h₂,e]
  have hx (j) := (hp j).trans_le (h.le j)
  let q := fun j => p j * x (g.turn j) / x j
  have hq : ∑ j, q j ≤ 1 := (h.support (x ∘ g.order true) (fun _ => (hx _).le)).trans_eq
    ((price_order V g true x).trans h.unit)
  have he (f : g.Index → ℝ) : ∑ j, f (g.turn j) = ∑ j, f j := (g.perm true).sum_comp _
  let δ := fun j => q j + q (g.turn j) - 2*p j
  have bound : ∑ j, δ j ≤ 0 := by
    simp only [δ,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,he,hs]
    linarith only [hq]
  have formula (j) :
      δ j = p j*(x (g.turn j)-x j)^2 / (x (g.turn j)*x j) := by
    have h₁ := hx j
    have h₃ := hx (g.turn j)
    dsimp only [δ,q]
    rw [h₂,pt]
    field_simp
    ring
  have pos (j) : 0 ≤ δ j := by
    rw [formula]
    exact div_nonneg (mul_nonneg (hp _).le (sq_nonneg _)) (mul_pos (hx _) (hx _)).le
  have hi' := (Finset.single_le_sum (fun j _ => pos j) (Finset.mem_univ i)).trans bound
  rw [formula] at hi'
  by_contra e'
  exact (div_pos (mul_pos (hp _) (sq_pos_of_ne_zero (sub_ne_zero.mpr e')))
    (mul_pos (hx _) (hx _))).not_ge hi'

end Kind
end Shannon.Flower.Wide
