module

public import Shannon.LayerQuotient

@[expose] public section

/-!
# Binary quotients and products

For two parts with no crossing edge, add their costs. If only one
type of crossing is excluded, use the ordered binary relation.
On a product, the costs of the factors multiply.
-/

noncomputable section
namespace Shannon.Layer
open Tensor Target
open scoped Classical

variable {ι κ : Type} {T : Graph} {G : Model ι} {w : ι → ℝ}
  {s a b : Finset ι}

structure Symm (G : Model ι) : Prop where
  rot : ∀ {i j k}, G.H i j k → G.H j k i
  swap : ∀ {i j k}, G.H i j k → G.H j i k

def Apart (G : Model ι) (a b c : Finset ι) : Prop :=
  ∀ ⦃i j k⦄, i ∈ a → j ∈ b → k ∈ c → G.H i j k → False

lemma sum_cost (V : Global T) (hw : ∀ i, 0 ≤ w i) (ha : a ⊆ s) (hb : b ⊆ s)
    (h : Symm G) (l : Apart G a a b) (r : Apart G b b a) :
    cost V G w a + cost V G w b ≤ cost V G w s := by
  let v := ![cost V G w a, cost V G w b]
  have e : (independent (Fin 2)).price V v = cost V G w a + cost V G w b := by
    rw [independent_price, Fin.sum_univ_two]
    · rfl
    · intro i; fin_cases i <;> apply cost_nonneg
  rw [← e]
  refine quotient V G w _ s ![a, b] v hw (by intro i; fin_cases i <;> assumption) ?_
    (by intro i; fin_cases i <;> exact le_rfl)
  intro i j k x y z hx hy hz p
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact ⟨rfl, rfl⟩
  · exact (l hx hy hz p).elim
  · exact (l hz hx hy (h.rot (h.rot p))).elim
  · exact (r hy hz hx (h.rot p)).elim
  · exact (l hy hz hx (h.rot p)).elim
  · exact (r hz hx hy (h.rot (h.rot p))).elim
  · exact (r hx hy hz p).elim
  · exact ⟨rfl, rfl⟩

lemma ordered_cost (V : Global T) (hw : ∀ i, 0 ≤ w i) (ha : a ⊆ s) (hb : b ⊆ s)
    (h : Symm G) (r : Apart G b b a) :
    S V (cost V G w a) (cost V G w b) ≤ cost V G w s := by
  refine quotient V G w ordered s ![a, b] _ hw (by intro i; fin_cases i <;> assumption)
    ?_ (by intro i; fin_cases i <;> exact le_rfl)
  intro i j k x y z hx hy hz p
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals change S2 _ _ _; try unfold S2; decide
  · exact (r hy hz hx (h.rot p)).elim
  · exact (r hz hx hy (h.rot (h.rot p))).elim
  · exact (r hx hy hz p).elim

def times (G : Model ι) (H : Model κ) : Model (ι × κ) :=
  ⟨fun i j k => G.H i.1 j.1 k.1 ∧ H.H i.2 j.2 k.2, fun _ => ⟨G.diag _, H.diag _⟩⟩

def tensor (w : ι → ℝ) (v : κ → ℝ) (x : ι × κ) := w x.1 * v x.2

lemma cost_times (V : Global T) (G : Model ι) (H : Model κ)
    {v : κ → ℝ} (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i) (s : Finset ι) (u : Finset κ) :
    cost V (times G H) (tensor w v) (s ×ˢ u) = cost V G w s * cost V H v u := by
  have support : (∃ x : s ×ˢ u, 0 < tensor w v x) ↔
      (∃ i : s, 0 < w i) ∧ (∃ j : u, 0 < v j) := by
    constructor
    · rintro ⟨⟨⟨i, j⟩, h⟩, hp⟩
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp h
      exact ⟨⟨⟨i, hi⟩, pos_of_mul_pos_left hp (hv j)⟩, ⟨⟨j, hj⟩, pos_of_mul_pos_right hp (hw i)⟩⟩
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact ⟨⟨(i, j), Finset.mem_product.mpr ⟨i.property, j.property⟩⟩, mul_pos hi hj⟩
  by_cases hz : ∃ x : s ×ˢ u, 0 < tensor w v x
  swap
  · simp only [cost, Model.price, hz, dite_false]
    rw [support, not_and_or] at hz
    rcases hz with h | h <;> simp [h]
  obtain ⟨hx, hy⟩ := support.mp hz
  let X := (block G s).graph (fun i => w i) hx
  let Y := (block H u).graph (fun j => v j) hy
  rw [cost, cost, cost, (block _ _).eq V hz, (block _ _).eq V hx, (block _ _).eq V hy,
    ← V.multiply X Y (Signed.product X Y) rfl]
  refine le_antisymm (V.transport _ _ ⟨fun i =>
      (⟨i.val.1, (Finset.mem_product.mp i.property).1⟩,
       ⟨i.val.2, (Finset.mem_product.mp i.property).2⟩), fun _ _ _ p => p, ?_⟩)
    (V.transport _ _ ⟨fun i => ⟨(i.1.val, i.2.val), Finset.mem_product.mpr
      ⟨i.1.property, i.2.property⟩⟩, fun _ _ _ p => p, ?_⟩)
  · exact fun i => (Real.toNNReal_mul (hw i.val.1)).symm
  · exact fun i => Real.toNNReal_mul (hw i.1.val)

lemma singleton_cost (V : Global T) (G : Model ι) (hw : ∀ i, 0 ≤ w i) (i : ι) :
    cost V G w {i} = w i := by
  refine le_antisymm (((block G {i}).upper V (w := fun j => w j.val)
    (fun _ => hw _)).trans ?_) ((block G {i}).lower V (fun j => w j.val) ⟨i, by simp⟩)
  rw [Finset.sum_coe_sort]
  simp

end Shannon.Layer
