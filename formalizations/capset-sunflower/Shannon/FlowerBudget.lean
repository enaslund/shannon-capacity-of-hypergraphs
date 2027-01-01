module

public import Shannon.FlowerTrees

@[expose] public section

/-!
# Product bounds with empty supports

The product of two nonnegative weight vectors can vanish. In this case
there is no nonzero subgraph to charge. The same cost inequality therefore
works whether or not each factor has a positive letter.
-/

noncomputable section
namespace Shannon.Flower.Trees
open Tensor Region

variable {Ω : Graph} {V : Global Ω} {α β : Type} {D : Host α} {E : Host β} {r s : ℝ}

structure Budget (V : Global Ω) (D : Host α) (r : ℝ) : Prop where
  nonneg : Nonneg D.w
  cost : Costs V D r ∨ r = 0 ∧ ∀ i, D.w i = 0

namespace Budget

lemma model (V : Global Ω) [Fintype α] (M : Model α) {w : α → ℝ} (h : Nonneg w) :
    Budget V (ground M w) (M.price V w) := by
  refine ⟨h, ?_⟩
  by_cases hp : ∃ i, 0 < w i
  · exact Or.inl (ground_cost V M h hp)
  · refine Or.inr ⟨by rw [Model.price, dite_eq_right hp], ?_⟩
    push Not at hp
    exact fun i => le_antisymm (hp i) (h i)

lemma pair (h : Budget V D r) (g : Budget V E s) :
    Budget V (cross D E) (r * s) := by
  refine ⟨fun _ => mul_nonneg (h.nonneg _) (g.nonneg _), ?_⟩
  rcases h.cost with h|⟨rfl, z⟩
  · rcases g.cost with g|⟨rfl, z⟩
    · exact Or.inl (h.cross g)
    · exact Or.inr ⟨mul_zero _, by simp [cross, z]⟩
  · exact Or.inr ⟨zero_mul _, by simp [cross, z]⟩

lemma bound (h : Budget V D r) {p : α → Prop} (k : Can V D p s) : s ≤ r := by
  rcases h.cost with h|⟨rfl, z⟩
  · exact h.bound k
  rcases k with e|⟨_, G, _, ⟨f⟩⟩
  · exact e.le
  obtain ⟨i, hi⟩ := G.property
  have h₀ := f.wt i
  rw [z] at h₀
  exact ((show (0 : ℝ) < G.val.mass i by exact_mod_cast hi).ne h₀).elim

lemma tree (h : Budget V D r) {R : Weak α} [∀ i j k, Decidable (R i j k)]
    (f : ℕ → α) (pr : Projects D R id)
    {t : Tree} (ht : t.check (fun i => [f i]) R = true) :
    t.run (exactPrices V) (fun i => D.w (f i)) ≤ r := by
  exact h.bound (t.sound _ R (exact_honest V) pr
    (fun i => Can.point (x := f i) (List.mem_singleton_self _) (h.nonneg _) rfl) ht)

end Budget
end Shannon.Flower.Trees
end

/-!
## A signed factor and an ordered bit

Use the four cells of weights `xc`, `xa`, `yb` and `ya`. Their quotient
first adds the two middle weights and then makes two ordered splits.
The other two cells of the product play no role.
-/

namespace Shannon.Flower.Trees
open Tensor Region
open Target (S A)
open Trees.Tree

local instance transferOrdered (i j k : Fin 2) : Decidable (S2 i j k) :=
  by unfold S2; infer_instance

variable {Ω : Graph} (V : Global Ω) {a b c x y : ℝ}

private lemma signed (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Budget V (ground Target.signed ![a, b, c]) (A V a b c) :=
  Budget.model V Target.signed (by intro i; fin_cases i <;> assumption)

private lemma ordered (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Budget V (ground Target.ordered ![x, y]) (S V x y) :=
  Budget.model V Target.ordered (by intro i; fin_cases i <;> assumption)

private def sun := pair true 0
private def plus := pair false 0

private def asCell (i : ℕ) := (Fin.ofNat 2 i, Fin.ofNat 3 (i / 2))

private def last := sun (sun (leaf 4) (plus (leaf 0) (leaf 3))) (leaf 1)

theorem signed_ordered (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    S V (S V (x * c) (x * a + y * b)) (y * a) ≤ A V a b c * S V x y := by
  have z := ((ordered V hx hy).pair (signed V ha hb hc)).tree asCell
    (R := together S2 (Ak 2)) (fun _ _ _ h => h) (t := last) (by decide +kernel)
  simp only [last, sun, plus, Tree.run, exactPrices, ↓reduceIte] at z
  norm_num [ground, cross, asCell, Fin.ofNat] at z
  rwa [mul_comm (A V a b c)]

end Shannon.Flower.Trees
