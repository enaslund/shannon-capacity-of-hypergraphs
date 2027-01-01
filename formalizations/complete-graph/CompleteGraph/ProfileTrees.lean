module

public import CompleteGraph.ProfileAxes
public import Shannon.RegionNode

@[expose] public section

/-!
# Checking mixed products

Use the same tree language as the binary sunflower proof. Small products
can also have signed ternary coordinates. At each internal node we test
all assignments of words to children, including repeated words.
-/

namespace Shannon.Complete.Profiles
open Tensor Target Region Flower Flower.Wide Flower.Mask
namespace Geometry

def Row (n : ℕ) (l : List ℕ) :=
  l ≠ [] ∧ l.Nodup ∧ ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, Reads n x y z → x=y ∧ y=z

def Pair (n : ℕ) (s : Bool) (l r : List ℕ) :=
  let f := ![l,r]
  ∀ i j k, ∀ x ∈ f i, ∀ y ∈ f j, ∀ z ∈ f k, Reads n x y z → split s i j k

def Triple (n : ℕ) (l r u : List ℕ) :=
  let f := ![l,r,u]
  ∀ i j k, ∀ x ∈ f i, ∀ y ∈ f j, ∀ z ∈ f k, Reads n x y z → Ak 2 i j k

instance (n l) : Decidable (Row n l) := by unfold Row; infer_instance
instance (n s l r) : Decidable (Pair n s l r) := by
  unfold Pair split S2
  infer_instance
instance (n l r u) : Decidable (Triple n l r u) := by unfold Triple Ak; infer_instance

def mixed (n : ℕ) : Tree → Bool
  | .row l => decide (Row n l)
  | .add t u => mixed n t && mixed n u && decide (Pair n false t.masks u.masks)
  | .ord t u => mixed n t && mixed n u && decide (Pair n true t.masks u.masks)
  | .signed t u v => mixed n t && mixed n u && mixed n v &&
      decide (Triple n t.masks u.masks v.masks)

def check (n : ℕ) (t : Tree) := if n = 0 then t.check else mixed n t

variable {T : Graph} {V : Global T} {n : ℕ} {w : ℕ → ℝ}
  {l r s : List ℕ} {a b c : ℝ}

abbrev Paid (V : Global T) (n : ℕ) (w : ℕ → ℝ) (l : List ℕ) (a : ℝ) :=
  Has V ⟨Reads n,w⟩ (fun x => x ∈ l) a

private theorem row (V : Global T) (hw : ∀ i, 0 < w i) (h : Row n l) :
    Paid V n w l (l.map w).sum := by
  apply Has.embed (Schedule.price_row V l hw h.1 h.2.1) Prod.fst
  · rintro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact hi
  · intro x y z hx hy hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hz
    exact fun e => Seeds.independent.mpr (h.2.2 _ hi _ hj _ hk e)
  · exact fun _ _ => rfl

private theorem couple {q : Bool} (A : Paid V n w l a) (B : Paid V n w r b)
    (h : Pair n q l r) : Paid V n w (l ++ r) (gate V q a b) := by
  refine Region.pair A B (fun _ hx => List.mem_append.mpr (.inl hx))
    (fun _ hx => List.mem_append.mpr (.inr hx)) ?_
  intro i j k x y z hx hy hz
  apply h i j k x _ y _ z
  · fin_cases k <;> exact hz
  · fin_cases i <;> exact hx
  · fin_cases j <;> exact hy

private theorem signed (A : Paid V n w l a) (B : Paid V n w r b) (C : Paid V n w s c)
    (h : Triple n l r s) : Paid V n w (l ++ r ++ s) (Target.A V a b c) := by
  refine Region.combine _ (diag n) Target.signed
    (P := fun i x => x ∈ ![l,r,s] i) (w := ![a,b,c]) ?_ ?_
    (fun i j k x y z hx hy hz => h i j k x hx y hy z hz)
  · intro i
    fin_cases i
    · exact A
    · exact B
    · exact C
  · intro i
    fin_cases i <;> simp <;> grind

private theorem valid (V : Global T) (hw : ∀ i, 0 < w i) (t : Tree) (e : mixed n t = true) :
    Paid V n w t.masks (t.eval V w) := by
  induction t with
  | row l => exact row V hw (of_decide_eq_true e)
  | add t u ht hu =>
    simp only [mixed,Bool.and_eq_true,decide_eq_true_eq] at e
    exact couple (ht e.1.1) (hu e.1.2) e.2
  | ord t u ht hu =>
    simp only [mixed,Bool.and_eq_true,decide_eq_true_eq] at e
    rw [Tree.eval,ordered_value V _ _ (hu e.1.2).pos]
    exact couple (ht e.1.1) (hu e.1.2) e.2
  | signed t u v ht hu hv =>
    simp only [mixed,Bool.and_eq_true,decide_eq_true_eq] at e
    exact signed (ht e.1.1.1) (hu e.1.1.2) (hv e.1.2) e.2

theorem sound (V : Global T) (hw : ∀ i, 0 < w i) (t : Tree) (e : check n t = true) :
    Paid V n w t.masks (t.eval V w) := by
  unfold check at e
  split at e
  next h => subst n; exact t.sound V hw e
  · exact valid V hw t e

end Geometry
end Shannon.Complete.Profiles
