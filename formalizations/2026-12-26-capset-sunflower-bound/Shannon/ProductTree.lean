module

public import Shannon.Charge

@[expose] public section

/-!
# Ordered and independent partitions of a finite product

The index of a leaf may denote any cell of a weighted host. Every node
checks all readings across its two child lists, including repetitions.
An ordered node uses a profile frequency and an independent node uses
a mixture share. Neither choice is used to justify the partition.
-/

namespace Shannon.ProductTree
open Tensor (Graph Global)
open Ledger

inductive Tree where
  | leaf (i : ℕ)
  | node (ordered : Bool) (tick : ℕ) (l r : Tree)
deriving Repr

def leaves : Tree → List ℕ
  | .leaf i => [i]
  | .node _ _ l r => leaves l ++ leaves r

/-- Label each occurrence by the side of the split. -/
def labels (l r : Tree) : List (Fin 2 × ℕ) :=
  (leaves l).map (0, ·) ++ (leaves r).map (1, ·)

def accepts (s : Bool) (i j k : Fin 2) : Bool :=
  if s then decide (i.val + j.val + k.val ≠ 2) else decide (i = j ∧ j = k)

def fits (R : ℕ → ℕ → ℕ → Bool) (s : Bool) (l r : Tree) : Bool :=
  let a := labels l r
  a.all fun x => a.all fun y => a.all fun z =>
    !(R x.2 y.2 z.2) || accepts s x.1 y.1 z.1

def check (R : ℕ → ℕ → ℕ → Bool) : Tree → Bool
  | .leaf _ => true
  | .node s _ l r => check R l && check R r && fits R s l r

noncomputable def eval {T : Graph} (V : Global T) (w : ℕ → ℝ) : Tree → ℝ
  | .leaf i => w i
  | .node s _ l r => Region.gate V s (eval V w l) (eval V w r)

def expr (input : ℕ → Expr) : Tree → Expr
  | .leaf i => input i
  | .node true t l r => gate t (expr input l) (expr input r)
  | .node false t l r => mixture (min t (10^12)) (expr input l) (expr input r)

variable {T : Graph} {V : Global T} {R : ℕ → ℕ → ℕ → Bool}
    {φ w : ℕ → ℝ}

private lemma marked {l r : Tree} (j : Fin 2) (a : ℕ)
    (ha : ![fun n => n ∈ leaves l,fun n => n ∈ leaves r] j a) :
    (j,a) ∈ labels l r := by
  fin_cases j
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩)

/-- Soundness needs only an upper relation. Extra forbidden readings
make the test more restrictive. -/
theorem inside (D : Region.Host ℕ) (pos : ∀ i, 0 < D.w i)
    (rel : ∀ i j k, D.H i j k → R i j k = true)
    (t : Tree) (ok : check R t = true) :
    Region.Has V D (fun i => i ∈ leaves t) (eval V D.w t) := by
  induction t with
  | leaf i => exact Region.point (x := i) List.mem_cons_self (pos i) rfl
  | node s t l r il ir =>
    simp only [check,Bool.and_eq_true] at ok
    obtain ⟨⟨hl,hr⟩,hf⟩ := ok
    apply Region.pair (s := s) (il hl) (ir hr)
      (fun _ hm => List.mem_append_left _ hm) (fun _ hm => List.mem_append_right _ hm)
    intro i j k a b c ha hb hc he
    simp only [fits,List.all_eq_true] at hf
    have u := hf (i,a) (marked i a ha) (j,b) (marked j b hb) (k,c) (marked k c hc)
    cases s <;> simpa [accepts,Region.split,S2,rel _ _ _ he] using u

theorem estimate {H X : ℝ → ℝ} {input : ℕ → Expr}
    (G : Good V H X φ) (A : ∀ i, Est φ (input i) (w i)) (t : Tree) :
    Est φ (expr input t) (eval V w t) := by
  induction t with
  | leaf i => exact A i
  | node s i l r il ir =>
    cases s
    · exact Est.mix G.zero i il ir
    · exact Est.gate G i il ir

/-- A finite tree and its frequency tape give a lower support for
the price of the product, before its auxiliary factors are deducted. -/
theorem support {H X : ℝ → ℝ} {input : ℕ → Expr}
    (G : Good V H X φ) (D : Region.Host ℕ) (A : ∀ i, Est φ (input i) (D.w i))
    (rel : ∀ i j k, D.H i j k → R i j k = true)
    (t : Tree) (ok : check R t = true)
    (P : Graph) (f : ℕ → P.val.Letter)
    (lift : ∀ i j k, P.val.H (f i) (f j) (f k) → D.H i j k)
    (mass : ∀ i, (P.val.mass (f i) : ℝ) = D.w i) :
    Est φ (expr input t) (V.val P) := by
  have b := inside (V := V) D (fun i => (A i).1) rel t ok
  have c := b.bound P f (fun i j k _ _ _ => lift i j k) (fun i _ => mass i)
  have a := estimate G A t
  exact ⟨a.1.trans_le c,a.2.trans (div_le_div_of_nonneg_right
    (Real.log_le_log a.1 c) (Real.log_pos (by norm_num)).le)⟩

end Shannon.ProductTree
