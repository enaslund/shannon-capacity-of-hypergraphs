module

public import Shannon.Blocks

/-!
# Small finite block trees

A node compares its children by a relation on their indices. To check
it, exclude every reading from a forbidden ordered triple of children.
Repetitions are allowed at all three loops. The price calculation is
separate from the checks on the underlying words.
-/

@[expose] public section
namespace Shannon

/-- The no-rainbow relation P. -/
def repeatModel : Model (Fin 3) :=
  ⟨fun x y z => x = y ∨ y = z ∨ z = x, fun _ => .inl rfl⟩

/-- The path L, with proper readings 011 and 122 up to permutation. -/
def pathModel : Model (Fin 3) where
  H x y z := (x = y ∧ y = z) ∨ (x.val + 1 = y.val ∧ y = z) ∨
    (y.val + 1 = z.val ∧ z = x) ∨ (z.val + 1 = x.val ∧ x = y)
  diag _ := .inl ⟨rfl, rfl⟩

def cycleModel : Model (Fin 3) := ⟨Cyclic3, fun _ => .inl ⟨rfl,rfl⟩⟩

inductive Gate
  | free (n : ℕ)
  | fan (k : ℕ)
  | tag
  | path

namespace Gate

abbrev arity : Gate → ℕ
  | .free n => n
  | .fan k => k + 1
  | .tag | .path => 3

abbrev Label (g : Gate) := Fin g.arity

def model : (g : Gate) → Model g.Label
  | .free n => discrete (Fin n)
  | .fan k => arms k
  | .tag => repeatModel
  | .path => pathModel

instance dec (g : Gate) (i j k : g.Label) : Decidable (g.model.H i j k) := by
  cases g <;> simp only [model, discrete, arms, Ak, repeatModel, pathModel] <;> infer_instance

noncomputable def cost (V : Valuation) : (g : Gate) → (g.Label → ℝ) → ℝ
  | .free _, w => ∑ i, w i
  | .fan k, w => (arms k).price V w
  | .tag, w => repeatModel.price V w
  | .path, w => pathModel.price V w

lemma cost_eq (V : Valuation) (g : Gate) (w : g.Label → ℝ) (hw : ∀ i, 0 ≤ w i) :
    g.cost V w = g.model.price V w := by
  cases g
  · exact (discrete_price V w hw).symm
  all_goals rfl

end Gate

inductive Tree (α : Type)
  | leaf (x : α)
  | node (g : Gate) (children : g.Label → Tree α)

namespace Tree

variable {α : Type}

def words : Tree α → List α
  | .leaf x => [x]
  | .node g t => (List.finRange g.arity).flatMap fun i => (t i).words

def apart (W : α → α → α → Bool) (a b c : List α) : Bool :=
  a.all fun x => b.all fun y => c.all fun z => !(W x y z)

def check (W : α → α → α → Bool) : Tree α → Bool
  | .leaf _ => true
  | .node g t =>
    let indices := List.finRange g.arity
    (indices.all fun i => (t i).check W) &&
    indices.all fun i => indices.all fun j => indices.all fun k =>
      decide (g.model.H i j k) || apart W (t i).words (t j).words (t k).words

noncomputable def value (V : Valuation) (w : α → ℝ) : Tree α → ℝ
  | .leaf x => w x
  | .node g t => g.cost V fun i => (t i).value V w

variable {D : Host α} {W : α → α → α → Bool} {V : Valuation}

theorem checked (t : Tree α) (h : t.check W) (rel : ∀ x y z, D.H x y z → W x y z)
    (hw : ∀ x, 0 ≤ D.w x) : Has V D (fun x => x ∈ t.words) (t.value V D.w) := by
  induction t with
  | leaf x => exact Has.point x (by simp [words]) (hw x) rfl
  | node g t ih =>
    simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      forall_const, Bool.or_eq_true, decide_eq_true_eq] at h
    have hs (i) := ih i (h.1 i)
    rw [value, Gate.cost_eq _ _ _ (fun i => (hs i).nonneg)]
    apply Has.gate _ hs
    · intro i x hx
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hx⟩
    · intro i j k x y z hx hy hz e
      rcases h.2 i j k with a|a
      · exact a
      simp only [apart, List.all_eq_true, Bool.not_eq_true'] at a
      exact Bool.noConfusion ((a x hx y hy z hz).symm.trans (rel x y z e))

/-- A node consisting solely of independent singletons. -/
def group (n : ℕ) (f : Fin n → α) := node (.free n) fun i => leaf (f i)

def pair (x y : Tree α) := node (.free 2) ![x, y]
def binary (x y : Tree α) := node (.fan 1) ![x, y]
def signed (x y z : Tree α) := node (.fan 2) ![x, y, z]
def triple (x y z t : Tree α) := node (.fan 3) ![x, y, z, t]

variable (V : Valuation) (w : α → ℝ)

lemma value_group (n : ℕ) (f : Fin n → α) :
    (group n f).value V w = ∑ i, w (f i) := rfl

lemma value_pair (x y : Tree α) :
    (pair x y).value V w = x.value V w + y.value V w :=
  Fin.sum_univ_two (fun i => (![x,y] i).value V w)

lemma value_binary (x y : Tree α) :
    (binary x y).value V w = V.B (x.value V w) (y.value V w) := by
  change (arms 1).price V _ = (arms 1).price V _
  congr 1
  funext i
  fin_cases i <;> rfl

lemma value_signed (x y z : Tree α) :
    (signed x y z).value V w = V.A (x.value V w) (y.value V w) (z.value V w) := by
  change (arms 2).price V _ = (arms 2).price V _
  congr 1
  funext i
  fin_cases i <;> rfl

lemma value_triple (x y z t : Tree α) :
    (triple x y z t).value V w = (arms 3).price V
      ![x.value V w, y.value V w, z.value V w, t.value V w] := by
  change (arms 3).price V _ = _
  congr 1
  funext i
  fin_cases i <;> rfl


end Tree
end Shannon

namespace Shannon.Tree

variable {α β : Type} [Fintype α] [Fintype β] (V : Valuation)

/-- Price a tree directly in the product of two weighted alphabets. -/
theorem in_product (M : Model α) (N : Model β) {u : α → ℝ} {v : β → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (t : Tree (α × β)) {W : α × β → α × β → α × β → Bool}
    (h : t.check W) (rel : ∀ x y z, M.H x.1 y.1 z.1 ∧ N.H x.2 y.2 z.2 → W x y z) :
    t.value V (fun i => u i.1 * v i.2) ≤ M.price V u * N.price V v := by
  let D := (Host.mk M u).prod ⟨N,v⟩
  have H := t.checked (D := D) (V := V) h rel fun _ => mul_nonneg (hu _) (hv _)
  unfold Model.price
  rw [← V.multiply]
  refine H.bound _ id (fun _ _ _ _ _ _ => id) (fun i _ => ?_)
  change u i.1 * v i.2 ≤ (((u i.1).toNNReal * (v i.2).toNNReal : NNReal) : ℝ)
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (hu _), Real.coe_toNNReal _ (hv _)]

end Shannon.Tree
