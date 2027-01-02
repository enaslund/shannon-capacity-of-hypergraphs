module

public import Shannon.Three

/-!
# Two quotients of the square of Cyclic₃

The three sum fibers give three times the no-rainbow price.
Four other words give a weighted path. A tag used at both edges
of the path yields nested arm prices.
-/

@[expose] public section
namespace Shannon

variable {α β : Type}

def Model.prod (M : Model α) (N : Model β) : Model (α × β) where
  H x y z := M.H x.1 y.1 z.1 ∧ N.H x.2 y.2 z.2
  diag _ := ⟨M.diag _, N.diag _⟩

noncomputable def Model.unit [Fintype α] (M : Model α) (V : Valuation) :=
  M.price V (fun _ => 1)

lemma Model.prod_unit [Fintype α] [Fintype β] (M : Model α) (N : Model β) (V : Valuation) :
    (M.prod N).unit V = M.unit V * N.unit V := by
  unfold unit price
  rw [← V.multiply]
  congr 1
  simp [graph, Model.prod, Weighted.prod]
  rfl

def tagPair := repeatModel.prod repeatModel

instance cycleDec (a b c : Fin 3) : Decidable (Cyclic3 a b c) := by
  unfold Cyclic3
  infer_instance

def cycleTest (x y z : Fin 3) := decide (Cyclic3 x y z)
def tagTest (x y z : Fin 3) := (x == y || y == z || z == x)
def pathTest (x y z : Fin 3) := decide (Gate.path.model.H x y z)

def both (f : α → α → α → Bool) (g : β → β → β → Bool) (x y z : α × β) :=
  f x.1 y.1 z.1 && g x.2 y.2 z.2

lemma cycle_true {x y z : Fin 3} : Cyclic3 x y z → cycleTest x y z := decide_eq_true
lemma tag_true {x y z : Fin 3} : repeatModel.H x y z → tagTest x y z := by
  simp [tagTest, repeatModel, or_assoc]

namespace Short
open Shannon.Tree

def fibers : Tree (Fin 3 × Fin 3) :=
  node .tag fun j => group 3 fun i => (i,j-i)

def path : Tree (Fin 3 × Fin 3) :=
  node .path ![leaf (0,0), leaf (2,2), pair (leaf (1,2)) (leaf (2,1))]

def twoTags : Tree (Fin 3 × Fin 3) :=
  signed (leaf (0,0))
    (signed (leaf (1,1)) (leaf (2,0)) (leaf (2,2)))
    (signed (leaf (1,2)) (leaf (2,0)) (leaf (2,1)))

def branch (a b c : Fin 3 × Fin 3) : Tree (Fin 3 × Fin 3 × Fin 3) :=
  triple (leaf (1,a)) (leaf (2,0,0)) (leaf (2,b)) (leaf (2,c))

def threeTags : Tree (Fin 3 × Fin 3 × Fin 3) :=
  let x := (0,1)
  let y := (1,2)
  let z := (2,2)
  triple (leaf (0,0,0)) (branch x y z) (branch y z x) (branch z x y)

theorem fibers_ok : fibers.check (both cycleTest cycleTest) := by decide +kernel
theorem path_ok : path.check (both cycleTest cycleTest) := by decide +kernel
theorem two_ok : twoTags.check (both pathTest tagTest) := by decide +kernel
theorem three_ok : threeTags.check (both pathTest (both tagTest tagTest)) := by decide +kernel

end Short

noncomputable section
namespace Valuation
open Shannon.Tree

variable (V : Valuation)

def t := cycleModel.unit V
def p := repeatModel.unit V
def path := pathModel.price V ![1,1,2]

theorem realize : ∃ V : Valuation, V.t = capacity Cyclic3 := by
  obtain ⟨W, hW⟩ := valuation_exists (cycleModel.graph fun _ => 1)
  exact ⟨W, hW.trans (Weighted.unit_capacity cycleModel)⟩

lemma unit_bounds (M : Model (Fin 3)) : 1 ≤ M.unit V ∧ M.unit V ≤ 3 := by
  refine ⟨M.lower V (fun _ => 1) 0, ?_⟩
  simpa [Model.unit] using M.upper V (w := fun _ => 1) fun _ => zero_le_one

lemma t_bounds : 1 ≤ V.t ∧ V.t ≤ 3 := V.unit_bounds _
lemma p_bounds : 1 ≤ V.p ∧ V.p ≤ 3 := V.unit_bounds _
lemma t_pos : 0 < V.t := zero_lt_one.trans_le V.t_bounds.1
lemma p_pos : 0 < V.p := zero_lt_one.trans_le V.p_bounds.1

private lemma in_square (t : Tree (Fin 3 × Fin 3)) (ht : t.check (both cycleTest cycleTest)) :
    t.value V (fun _ => 1) ≤ V.t^2 := by
  have h := in_product V cycleModel cycleModel (fun _ => zero_le_one)
    (fun _ => zero_le_one) t ht (fun _ _ _ h =>
      Bool.and_eq_true_iff.mpr ⟨cycle_true h.1, cycle_true h.2⟩)
  rw [sq]
  simpa only [one_mul] using! h

lemma tag_bound : 3 * V.p ≤ V.t^2 := by
  have h := V.in_square Short.fibers Short.fibers_ok
  change repeatModel.price V (fun _ => ∑ _ : Fin 3, (1:ℝ)) ≤ _ at h
  have e := repeatModel.scale V (fun _ => 1) (by norm_num : (0:ℝ) ≤ 3)
  simp only [mul_one] at e
  simpa [e, p, Model.unit] using h

lemma path_bound : V.path ≤ V.t^2 := by
  have h := V.in_square Short.path Short.path_ok
  let w : Fin 3 → ℝ := fun i =>
    (![leaf (0,0), leaf (2,2), pair (leaf (1,2)) (leaf (2,1))] i :
      Tree (Fin 3 × Fin 3)).value V (fun _ => 1)
  change pathModel.price V w ≤ _ at h
  have e : w = ![1,1,2] := by
    funext i; fin_cases i <;> norm_num [w, value_pair, value]
  rwa [e] at h

private lemma path_weights : ∀ i, 0 ≤ ![(1:ℝ),1,2] i := by
  intro i; fin_cases i <;> norm_num

lemma two_tags : V.F 1 (V.F 1 2) ≤ V.path * V.p := by
  have h := in_product V pathModel repeatModel path_weights (fun _ => zero_le_one) _
    Short.two_ok (fun _ _ _ h => Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.1, tag_true h.2⟩)
  simpa [Short.twoTags, value_signed, value, F, A] using! h

lemma three_tags : V.three 1 (V.three 1 2) ≤ V.path * V.p^2 := by
  have h := in_product V pathModel tagPair path_weights (fun _ => zero_le_one) _
    Short.three_ok (fun _ _ _ h => Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true h.1, Bool.and_eq_true_iff.mpr ⟨tag_true h.2.1, tag_true h.2.2⟩⟩)
  rw [sq, p, ← Model.prod_unit]
  simpa [Short.threeTags, Short.branch, value_triple, value, three] using! h

lemma fourth_power : 3 * V.F 1 (V.F 1 2) ≤ V.t^4 := by
  have h := mul_le_mul V.path_bound V.tag_bound (by have := V.p_pos; positivity)
    (sq_nonneg _)
  linarith only [h, V.two_tags]

lemma sixth_power : 36 ≤ V.t^6 := by
  have ht := V.three_tags
  rw [V.three_identity zero_le_one (by norm_num : (0:ℝ) ≤ 2),
    V.three_identity zero_le_one (by norm_num)] at ht
  have h := mul_le_mul V.path_bound
    (pow_le_pow_left₀ (by have := V.p_pos; positivity) V.tag_bound 2)
    (sq_nonneg _) (sq_nonneg _)
  linarith only [ht,h]

end Valuation

theorem cube_root_bound : (6:ℝ) ^ (1/3:ℝ) ≤ capacity Cyclic3 := by
  obtain ⟨V,h⟩ := Valuation.realize
  rw [← h]
  apply le_of_pow_le_pow_left₀ (show 6 ≠ (0:ℕ) by decide) V.t_pos.le
  rw [← Real.rpow_mul_natCast (by norm_num)]
  norm_num
  exact V.sixth_power

end
end Shannon
