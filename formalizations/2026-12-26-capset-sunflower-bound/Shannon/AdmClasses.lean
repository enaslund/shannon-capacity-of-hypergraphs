module

public import Shannon.AdmPositions

@[expose] public section

/-!
# Prices for parity classes on an arbitrary mask

Any tree combining two disjoint masks can use different estimates
for different rectangles. Its finite check sees every possible pair
of labels, including both labels of a union such as the even class
together with the zero word.
-/

namespace Shannon.Adm.Partition
open Tensor Region Finset

def part : ℕ → List Sign
  | 0 => [0]
  | 1 => [1]
  | 2 => [2]
  | 3 => [0,1]
  | 4 => [0,2]
  | _ => []

variable {Ω : Graph}

def Class (V : Global Ω) (w : Assignment) (s : Mask) (i : ℕ) (r : ℝ) : Prop :=
  Covers V (space w s) (colour s) (part i) r

variable {V : Global Ω} {w : Assignment} {s t : Mask} {a b c d : ℝ}

lemma Class.block (ha : Class V w s 0 a) (hb : Class V w s 1 b) (hc : Class V w s 2 c) :
    Block V (space w s) (colour s) ⟨a,b,c⟩ := by
  refine ⟨colour_project w s,fun i => ?_⟩
  fin_cases i <;> assumption

lemma colour_point (j : ℕ) (x : Word) : colour {j} x = x j := by
  simp [colour,vacant,count,filter_singleton]
  generalize x j = a
  fin_cases a <;> simp

local instance (x y z : Fin 2) : Decidable (S2 x y z) := by unfold S2; infer_instance

lemma initial_point (V : Global Ω) {j : ℕ} (hw : Nonneg (w j)) (i : Sign) :
    Covers V (space w {j}) (colour {j}) [i] (w j i) := by
  refine Can.point (x := fun _ => i) ?_ (hw i) ?_
  · simp [colour_point]
  · simp [space]

lemma initial_pair (V : Global Ω) {j : ℕ} (hw : Nonneg (w j)) (i : Sign) (hi : i ≠ 0) :
    Covers V (space w {j}) (colour {j}) [0,i] (S V (w j i) (w j 0)) := by
  have h := sun_cover (colour_project w {j}) (s := [i]) (t := [0]) ?_
    (initial_point V hw i) (initial_point V hw 0)
  · exact h.widen (by simp [or_comm])
  · fin_cases i
    · exact (hi rfl).elim
    · decide
    · decide

def rect {ι κ : Type} (a : List ι) (b : List κ) :=
  a.flatMap fun i => b.map fun j => (i,j)

lemma rectangle {α β ι κ : Type} {D : Host α} {E : Host β} {π : α → ι} {ρ : β → κ}
    {u : List ι} {v : List κ} (p : Covers V D π u a) (q : Covers V E ρ v b) :
    Covers V (cross D E) (Prod.map π ρ) (rect u v) (a*b) :=
  cross_can p q fun _ _ hx hy =>
    List.mem_flatMap.mpr ⟨_,hx,List.mem_map.mpr ⟨_,hy,rfl⟩⟩

def classLabels (i : ℕ) := rect (part (i/5)) (part (i%5))

def classCheck (i : ℕ) (t : Tree) := t.check classLabels column &&
  decide (∀ u ∈ t.labels classLabels, combine u ∈ part i)

noncomputable def rectMass (x y : ℕ → ℝ) (i : ℕ) := x (i/5) * y (i%5)

theorem combine_classes {P : Prices ℝ} {x y : ℕ → ℝ} {j : ℕ} {T : Tree}
    (d : Disjoint s t) (hP : Honest V P)
    (hx : ∀ i, Class V w s i (x i)) (hy : ∀ i, Class V w t i (y i))
    (h : classCheck j T = true) :
    Class V w (s∪t) j (T.run P (rectMass x y)) := by
  simp only [classCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have pr := (colour_project w s).cross (colour_project w t)
  have e := Tree.sound classLabels column (w := rectMass x y) hP pr
    (fun i => rectangle (hx (i/5)) (hy (i%5))) T h.1
  refine sewn_can d e ?_
  intro a b u
  rw [colour_union d,sewn_left (colour_respects s),sewn_right (colour_respects t) d]
  exact h.2 _ u

theorem close_classes {q : ℝ} (h : Costs V (space w s) q)
    (ha : Class V w s 0 a) (hb : Class V w s 1 b) (hc : Class V w s 2 c) :
    A V a b c ≤ q :=
  (ha.block hb hc).bound h

end Shannon.Adm.Partition
