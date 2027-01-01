module

public import Shannon.Target

@[expose] public section

/-!
# Capacity with letter weights

A codeword has the product of its letter weights. To pass between actual
capacities and simultaneous valuations we use two facts. Every valuation
dominates the capacity. A valuation with this weighted graph as target
attains it. Both statements apply to the product of different alphabets.
-/

noncomputable section
namespace Shannon
open Tensor

/-- A weighted code has the sum of the product weights of its words.
We use this definition for nonnegative letter weights. -/
def weightedRates {α : Type} (H : Weak α) (u : α → ℝ) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (_ : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (∑ i, ∏ j, u (w i j)) ^ (n⁻¹ : ℝ)}

/-- The supremum of the nth roots of weighted code sizes. -/
def weightedCapacity {α : Type} (H : Weak α) (u : α → ℝ) : ℝ :=
  sSup (weightedRates H u)

/-- A capset coordinate and a sunflower coordinate with weights x and y. -/
def capsetSunflower (x y : ℝ) : ℝ :=
  weightedCapacity (fun i j k : Fin 3 × Fin 2 => C3 i.1 j.1 k.1 ∧ S2 i.2 j.2 k.2)
    (fun a => if a.2 = 0 then x else y)

namespace Capflower

variable {T : Graph} (V : Global T)

private lemma rate_le {α : Type} [Fintype α] (M : Model α) {u : α → ℝ}
    (h : ∃ a, 0 < u a) (hu : ∀ i, 0 ≤ u i) :
    ∀ r ∈ weightedRates M.H u, r ≤ M.price V u := by
  rw [M.eq V h]
  obtain ⟨a,ha⟩ := h
  rintro r ⟨n,hn,ι,f,w,hw,rfl⟩
  apply le_of_pow_le_pow_left₀ hn.ne' (V.pos _).le
  have hp : 0 ≤ ∑ i, ∏ j, u (w i j) :=
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hu _
  rw [Real.rpow_inv_natCast_pow hp hn.ne']
  simpa only [Model.graph,Real.coe_toNNReal _ (hu _)] using V.code_bound (M.graph u ⟨a,ha⟩) hn w hw

lemma weighted_le {α : Type} [Fintype α] (M : Model α) {u : α → ℝ}
    (h : ∃ a, 0 < u a) (hu : ∀ i, 0 ≤ u i) :
    weightedCapacity M.H u ≤ M.price V u := by
  refine csSup_le ?_ (rate_le V M h hu)
  obtain ⟨a,_⟩ := h
  exact ⟨_,1,by decide, Unit, inferInstance, fun _ _ => a,
    fun _ _ _ _ => ⟨rfl,rfl⟩, rfl⟩

open Slopes Real

private theorem upper (X : Graph) (V : Global X) (b : ℝ) (hb : 0 < b)
    (bound : ∀ {n : ℕ}, 0 < n → ∀ {ι : Type} [Fintype ι] {w : ι → Fin n → X.val.Letter},
      IsCode X.val.H w → ∑ i, ∏ j, (X.val.mass (w i j) : ℝ) ≤ b ^ n) :
    V.val X ≤ b := by
  refine V.closed (P := fun v => v X ≤ b) ∅ (isClosed_le (continuous_apply _) continuous_const) ?_
  rintro v ⟨n,G,t,A,rfl,_,he⟩
  rw [he, Growth.Limit.value, A.target]
  apply le_trans _ (rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) hb).le
  apply rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
  apply F_le (positive G)
  intro m hm C hC
  rw [← logb_pow]
  apply logb_le_logb_of_le (by norm_num) hC
  simp only [Code.mass,weight_unpack]
  exact bound hm (unpack_isCode C)

/-- Exactness at a weighted target, using the definition by finite code rates. -/
theorem weighted_eq {α : Type} [Fintype α] (M : Model α) {u : α → ℝ}
    (h : ∃ a, 0 < u a) (hu : ∀ i, 0 ≤ u i) (V : Global (M.graph u h)) :
    weightedCapacity M.H u = M.price V u := by
  refine le_antisymm (weighted_le V M h hu) ?_
  have hp : ∀ r ∈ weightedRates M.H u, r ≤ weightedCapacity M.H u :=
    fun _ => le_csSup ⟨_,rate_le V M h hu⟩
  have pos : 0 < weightedCapacity M.H u := by
    obtain ⟨a,ha⟩ := h
    exact ha.trans_le (hp _ ⟨1,by decide, Unit, inferInstance, fun _ _ => a,
      fun _ _ _ _ => ⟨rfl,rfl⟩, by simp⟩)
  rw [M.eq V h]
  apply upper _ V _ pos
  intro n hn
  change ∀ {ι : Type} [Fintype ι] {w : ι → Fin n → α}, IsCode M.H w →
    (∑ i, ∏ j, ((u (w i j)).toNNReal : ℝ)) ≤ _
  intro ι f w hw
  have e := hp _ ⟨n,hn,ι,f,w,hw,rfl⟩
  have p : 0 ≤ ∑ i, ∏ j, u (w i j) :=
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hu _
  have t := pow_le_pow_left₀ (rpow_nonneg p _) e n
  rw [rpow_inv_natCast_pow p hn.ne'] at t
  simpa only [Real.coe_toNNReal _ (hu _)] using t

end Capflower
end Shannon
