module

public import Corners.Coding.Weights

/-! # Two successive choices of labels -/

@[expose] public section
noncomputable section
namespace Corners.Coding
open Finset

variable {I J K L V : Type}

def Balanced [Add V] [Zero V] (Y : Axis → I → V) : Prop :=
  ∀ i, Y 0 i + Y 1 i + Y 2 i = 0

def triple (Y : Axis → I → V) (i : I) : Axis → V := fun a => Y a i

def energy [Fintype J] (Y : Axis → I → J → ℤ) (i : I) :=
  ∑ j, (Y 0 i j - Y 1 i j)^2

lemma Balanced.resolve [Fintype J] {Y : Axis → I → J → ℤ} (h : Balanced Y)
    (e : ∀ i j, energy Y i = energy Y j)
    {i j k : I} (hx : Y 0 i = Y 0 k) (hy : Y 1 i = Y 1 j) (hz : Y 2 j = Y 2 k) :
    triple Y i = triple Y j ∧ triple Y i = triple Y k := by
  have hs : Y 0 j + Y 1 j = Y 0 k + Y 1 k := by
    apply add_right_cancel (b := Y 2 k)
    rw [h k,← hz,h j]
  have hsum : ∑ t, 2*(Y 0 i t - Y 0 j t)^2 = energy Y j + energy Y k - 2*energy Y i := by
    simp only [energy, Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    have H := congrFun hs t
    simp only [Pi.add_apply,← hx,← hy] at H ⊢
    rw [show Y 1 k t = Y 0 j t + Y 1 i t - Y 0 i t by linarith]
    ring
  rw [← e i j,← e i k,show energy Y i + energy Y i - 2*energy Y i = 0 by ring] at hsum
  have h₀ : Y 0 i = Y 0 j := by
    funext t
    have H := (sum_eq_zero_iff_of_nonneg (by intros; positivity)).mp hsum t (mem_univ _)
    nlinarith
  rw [← h₀,hx,← hy] at hs
  have h₁ := add_left_cancel hs
  have h₂ : Y 2 i = Y 2 j := by
    have H := h i
    rw [h₀,hy] at H
    exact add_left_cancel (H.trans (h j).symm)
  constructor <;> funext a <;> fin_cases a
  · exact h₀
  · exact hy
  · exact h₂
  · exact hx
  · exact h₁
  · exact h₂.trans hz

lemma code_bound {p : ℕ} [NeZero p] [Fintype I] [Fintype K] [Nonempty K]
    {x y : I → K → ZMod p} (h : Code x y) :
    (Fintype.card I : ℝ) ≤ theta p ^ Fintype.card K := by
  let e := (Fintype.equivFin K).symm
  have H : Code (fun i j => x i (e j)) (fun i j => y i (e j)) := by
    intro i j k hx hy hz
    apply h i j k
    · exact funext (e.surjective.forall.mpr (congrFun hx))
    · exact funext (e.surjective.forall.mpr (congrFun hy))
    · exact funext (e.surjective.forall.mpr (congrFun hz))
  exact (Nat.cast_le.mpr H.card_le).trans (r_le_pow _ _ Fintype.card_pos)

def context (X : Axis → I → V) (Y : Axis → I → J) :=
  fun a i => (X a i,triple Y i)

/-- Each stage pays a constant times the square of its maximum list size. -/
theorem pack {p : ℕ} [NeZero p] [Fintype I] [Nonempty I] [Fintype K] [Nonempty K]
    [Fintype J] [Fintype L]
    {X : Axis → I → K → ZMod p} {Y : Axis → I → J → ℤ} {Z : Axis → I → L → ℤ}
    (hx : Balanced X) (hy : Balanced Y) (hz : Balanced Z)
    (ey : ∀ i j, energy Y i = energy Y j) (ez : ∀ i j, energy Z i = energy Z j)
    (hi : Function.Injective (triple Z))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (c : ∀ l, Cost (X l) (Y l) (fun _ => a))
    (d : ∀ l, Cost (context X Y l) (Z l) (fun _ => b)) :
    (Fintype.card I:ℝ) * (a*b)^2 ≤ 1152^2 * theta p ^ Fintype.card K := by
  classical
  obtain ⟨u⟩ := ‹Nonempty I›
  obtain ⟨s,_,hs,h₁⟩ := prune univ X Y hy ha ((c 0).le_one u)
    (fun l i => (c l).card (fun _ _ => le_rfl) i)
  obtain ⟨t,ht,hc,h₂⟩ := prune s (context X Y) Z hz hb ((d 0).le_one u)
    (fun l i => (d l).card (fun _ _ => le_rfl) i)
  have H : Code (fun i : t => X 0 i) (fun i : t => X 1 i) := by
    intro i j k h₀ h₁' h₂'
    have h₂'' : X 2 j = X 2 k :=
      add_left_cancel ((hx j).trans (by rw [h₂',hx]))
    obtain ⟨hij,hik⟩ := hy.resolve ey (h₁ 0 _ (ht i.2) _ (ht k.2) h₀)
      (h₁ 1 _ (ht i.2) _ (ht j.2) h₁') (h₁ 2 _ (ht j.2) _ (ht k.2) h₂'')
    obtain ⟨e₁,e₂⟩ := hz.resolve ez
      (h₂ 0 _ i.2 _ k.2 (Prod.ext h₀ hik)) (h₂ 1 _ i.2 _ j.2 (Prod.ext h₁' hij))
      (h₂ 2 _ j.2 _ k.2 (Prod.ext h₂'' (hij.symm.trans hik)))
    exact ⟨Subtype.ext (hi e₁),Subtype.ext (hi e₂)⟩
  have h := code_bound H
  rw [Fintype.card_coe] at h
  rw [card_univ] at hs
  linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg b)]

end Corners.Coding
