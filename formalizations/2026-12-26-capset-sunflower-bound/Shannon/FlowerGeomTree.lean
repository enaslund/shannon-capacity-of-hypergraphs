module

public import Shannon.FlowerGeomCube

@[expose] public section

/-!
# Literal binary and signed quotient trees

The tests concern only the lists of masks. Their validity implies a
lower price for all positive weights, including nonuniform inputs.
-/

noncomputable section
namespace Shannon.Flower.Mask

open Tensor Target

inductive Tree
  | row (l : List ℕ)
  | add (t u : Tree)
  | ord (t u : Tree)
  | signed (t u v : Tree)

namespace Tree

def one (x : ℕ) := row [x]

def masks : Tree → List ℕ
  | row l => l
  | add t u | ord t u => t.masks ++ u.masks
  | signed t u v => t.masks ++ u.masks ++ v.masks

def check : Tree → Bool
  | row l => decide (Independent l)
  | add t u => t.check && u.check && decide (Avoid t.masks u.masks ∧ Avoid u.masks t.masks)
  | ord t u => t.check && u.check && decide (Avoid t.masks u.masks)
  | signed t u v => t.check && u.check && v.check && decide (Separate t.masks u.masks v.masks)

variable {T : Graph} (V : Global T)

def eval (w : ℕ → ℝ) : Tree → ℝ
  | row l => (l.map w).sum
  | add t u => t.eval w + u.eval w
  | ord t u => S V (t.eval w) (u.eval w)
  | signed t u v => A V (t.eval w) (u.eval w) (v.eval w)

theorem sound {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (t : Tree) (h : t.check = true) :
    Pay V w t.masks (t.eval V w) := by
  induction t with
  | row l => exact Mask.row V hw (of_decide_eq_true h)
  | add t u ht hu =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact (ht h.1.1).sum (hu h.1.2) h.2
  | ord t u ht hu =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact (ht h.1.1).ord (hu h.1.2) h.2
  | signed t u v ht hu hv =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact (ht h.1.1.1).signed (hu h.1.1.2) (hv h.1.2) h.2

end Tree

variable {T : Graph} (V : Global T) {w : ℕ → ℝ} {a b c d : ℝ} {l r s t : List ℕ}

def Shell (l r s t : List ℕ) : Prop :=
  let f := ![l,r,s,t]
  ∀ i j k, ∀ x ∈ f i, ∀ y ∈ f j, ∀ z ∈ f k, Reads x y z → Seeds.H i j k

instance (l r s t) : Decidable (Shell l r s t) := by unfold Shell Seeds.H; infer_instance

open Schedule in
theorem Pay.shell {V : Global T} (h : Pay V w l a) (u : Pay V w r b) (v : Pay V w s c)
    (q : Pay V w t d) (p : Shell l r s t) :
    Pay V w (l ++ r ++ s ++ t) (shell.price V ![a,b,c,d]) := by
  refine node Schedule.shell ![l,r,s,t] ![a,b,c,d] ?_ ?_ p
  · intro i
    fin_cases i
    · exact h
    · exact u
    · exact v
    · exact q
  · intro i
    fin_cases i <;> simp <;> grind

lemma S_mul {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) : S V (r*a) (r*b) = r*S V a b := by
  rw [S,S,← ordered.scale V _ hr]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma A_mul {r : ℝ} (hr : 0 ≤ r) (a b c : ℝ) :
    A V (r*a) (r*b) (r*c) = r*A V a b c := by
  rw [A,A,← signed.scale V _ hr]
  congr 1
  funext i
  fin_cases i <;> rfl

end Shannon.Flower.Mask
