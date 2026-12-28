module

public import Shannon.AdmArena

@[expose] public section

/-!
# Costs allowing an empty support

The product of two nonnegative weight vectors can vanish. In this case
there is no nonzero subgraph to charge. The same cost inequality therefore
works whether or not each factor has a positive letter.
-/
noncomputable section
namespace Shannon.AdmVal
open Tensor Region Adm Adm.Partition

variable {Ω : Graph} {V : Global Ω} {α β : Type} {D : Host α} {E : Host β} {r s : ℝ}

structure Budget (V : Global Ω) (D : Host α) (r : ℝ) : Prop where
  nonneg : Nonneg D.w
  cost : Costs V D r ∨ r = 0 ∧ ∀ i, D.w i = 0

namespace Budget

lemma model (V : Global Ω) [Fintype α] (M : Model α) {w : α → ℝ} (h : Nonneg w) :
    Budget V (ground M w) (M.price V w) := by
  refine ⟨h,?_⟩
  by_cases hp : ∃ i, 0 < w i
  · exact Or.inl (ground_cost V M h hp)
  · refine Or.inr ⟨by rw [Model.price,dite_eq_right hp],?_⟩
    push Not at hp
    exact fun i => le_antisymm (hp i) (h i)

lemma pair (h : Budget V D r) (g : Budget V E s) :
    Budget V (cross D E) (r*s) := by
  refine ⟨fun _ => mul_nonneg (h.nonneg _) (g.nonneg _),?_⟩
  rcases h.cost with h|⟨rfl,z⟩
  · rcases g.cost with g|⟨rfl,z⟩
    · exact Or.inl (h.cross g)
    · exact Or.inr ⟨mul_zero _,by simp [cross,z]⟩
  · exact Or.inr ⟨zero_mul _,by simp [cross,z]⟩

lemma bound (h : Budget V D r) {p : α → Prop} (k : Can V D p s) : s ≤ r := by
  rcases h.cost with h|⟨rfl,z⟩
  · exact h.bound k
  rcases k with e|⟨_,G,_,⟨f⟩⟩
  · exact e.le
  obtain ⟨i,hi⟩ := G.property
  have h₀ := f.wt i
  rw [z] at h₀
  exact ((show (0:ℝ) < G.val.mass i by exact_mod_cast hi).ne h₀).elim

lemma tree (h : Budget V D r) {R : Weak α} [∀ i j k, Decidable (R i j k)]
    (f : ℕ → α) (pr : Projects D R id)
    {t : Tree} (ht : t.check (fun i => [f i]) R = true) :
    t.run (exactPrices V) (fun i => D.w (f i)) ≤ r := by
  exact h.bound (t.sound _ R (exact_honest V) pr
    (fun i => Can.point (x := f i) (List.mem_singleton_self _) (h.nonneg _) rfl) ht)

end Budget
end Shannon.AdmVal
