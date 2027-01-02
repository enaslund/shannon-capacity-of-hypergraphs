module

public import Petals.Layers
public import Petals.Price
public import Mathlib.Tactic.FinCases

/-!
# Regular 10-site positions for four petals

A two-mask is the zero symbol. The two disjoint families of five-masks
are the other symbols. In a weak reading containing both sizes, exactly
one row is small, and the large masks coincide.
-/

@[expose] public section
noncomputable section
namespace Shannon.Petals
open Finset

namespace Four
open Mask

def letter (t : Fin 3) : Finset (Mask 10) :=
  if t = 0 then full 10 2 else if t = 1 then pos5 else neg5

lemma letter_layer (t : Fin 3) : Layer 4 10 (if t = 0 then 2 else 5) (letter t) := by
  unfold letter
  split
  · exact full_layer _ (by decide)
  · split
    · exact pos5_layer
    · exact neg5_layer

lemma letter_card (t : Fin 3) : ((letter t).card : ℝ) = price t := by
  have e : (10:ℕ).choose 2 = 45 := by decide
  unfold letter price
  split_ifs <;> simp [e]

private lemma sign_eq {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0)
    {z : Mask 10} (a : z ∈ letter i) (b : z ∈ letter j) : i = j := by
  simp only [letter, ite_eq_right hi, ite_eq_right hj] at a b
  split at a <;> split at b
  · omega
  · exact (disjoint_left.mp disjoint5 a b).elim
  · exact (disjoint_left.mp disjoint5 b a).elim
  · omega

private lemma projection {t : Fin 4 → Fin 3} {z : Fin 4 → Mask 10}
    (hz : ∀ i, z i ∈ letter (t i)) (hw : Mask.Weak z)
    {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    Ak 2 (t i) (t j) (t l) := by
  have hc (a) := (letter_layer (t a)).size _ (hz a)
  have same (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (ha : t a = 0) : t b = t c := by
    by_cases h : (sites z).card < 5
    · have e (d) : t d = 0 := by
        have := (card_le_card (Mask.sub z d)).trans_lt h
        rw [hc] at this
        split at this <;> omega
      rw [e b, e c]
    have ha' : (z a).card = 2 := by simp [hc,ha]
    have ne (d) (hd : a ≠ d) : t d ≠ 0 := by
      intro e
      have hu := (card_le_card (hw.cover hd)).trans (card_union_le _ _)
      rw [ha', hc, ite_eq_left e] at hu
      omega
    have hu : (sites z).card ≤ 5 := by
      have e := sum_le_card_nsmul (univ.erase a) (fun i => (z i).card) 5
        (fun i _ => by rw [hc]; split <;> decide)
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul] at e
      have hh := hw.total
      rw [← add_sum_erase _ _ (mem_univ a), ha'] at hh
      omega
    have eq (d) (hd : a ≠ d) : z d = sites z :=
      eq_of_subset_of_card_le (Mask.sub z d) (by rw [hc, ite_eq_right (ne d hd)]; exact hu)
    exact sign_eq (ne b hab) (ne c hac) ((eq b hab) ▸ hz b) ((eq c hac) ▸ hz c)
  by_cases hi : t i = 0
  · exact .inr (.inr (.inl ⟨hi,same i j l hij hil hi⟩))
  by_cases hj : t j = 0
  · exact .inr (.inr (.inr (.inl ⟨hj,same j i l hij.symm hjl hj⟩)))
  by_cases hl : t l = 0
  · exact .inr (.inr (.inr (.inr ⟨hl,same l i j hil.symm hjl.symm hl⟩)))
  exact .inr (.inl ⟨hi,hj,hl⟩)

/-- A code with mask sizes restricted to the two regular layers. -/
structure Regular (α : Type) where
  Id : Type
  finite : Fintype Id
  row : Id → α → Mask 10
  sizes : ∀ i a, (row i a).card = 2 ∨ (row i a).card = 5
  code : ∀ x : Fin 4 → Id, (∀ a, Mask.Weak fun i => row (x i) a) → ∀ i j, x i = x j

attribute [instance] Regular.finite

variable {α ι : Type}

def Regular.count (C : Regular α) : ℝ := Fintype.card C.Id

private theorem lift [Fintype ι] [Fintype α] {w : ι → α → Fin 3} (hw : Triple w) :
    ∃ C : Regular α, C.count = cost w := by
  classical
  let B (i : ι) := (a : α) → ↥(letter (w i a))
  let z (x : Σ i, B i) (a : α) : Mask 10 := (x.2 a).val
  have hz (x : Σ i, B i) (a : α) : z x a ∈ letter (w x.1 a) := (x.2 a).property
  refine ⟨⟨Σ i, B i, inferInstance,z,?_,?_⟩,?_⟩
  · intro x a
    rw [(letter_layer _).size _ (hz x a)]
    split <;> simp
  · intro x h
    have e (i j l : Fin 4) (h₁ : i ≠ j) (h₂ : i ≠ l) (h₃ : j ≠ l) :=
      hw (x i).1 (x j).1 (x l).1 fun a =>
        projection (fun p => hz (x p) a) (h a) h₁ h₂ h₃
    obtain ⟨h₁,h₂⟩ := e 0 1 2 (by decide) (by decide) (by decide)
    have h₃ := (e 1 2 3 (by decide) (by decide) (by decide)).2
    have he (i) : (x i).1 = (x 3).1 := by fin_cases i <;> simp [h₁,h₂,h₃]
    obtain ⟨i,y,rfl⟩ := same_fiber 0 x fun p q => (he p).trans (he q).symm
    intro p q
    have ey : y p = y q := funext fun a => Subtype.ext
      ((letter_layer (w i a)).code (fun d => (y d a).val) (fun d => (y d a).property) (h a) p q)
    simp [ey]
  · change (Fintype.card (Σ i, B i) : ℝ) = _
    simp [B, Fintype.card_sigma,Fintype.card_pi,letter_card,cost]

/-- Repeat a regular code on disjoint sets of positions, padding
unused positions with a fixed two-mask. -/
private theorem repeat_code {β : Type} [Fintype α] [Fintype β]
    (C : Regular α) (q : ℕ) (hq : q * Fintype.card α ≤ Fintype.card β) :
    ∃ D : Regular β, D.count = C.count^q := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin q × α) ≤ Fintype.card β by simpa using hq)
  let z (i : Fin q → C.Id) (p : Fin q × α) := C.row (i p.1) p.2
  let d : Mask 10 := {0,1}
  let row (i : Fin q → C.Id) := Function.extend e (z i) (fun _ => d)
  refine ⟨⟨Fin q → C.Id,inferInstance,row,?_,?_⟩,?_⟩
  · intro i b
    by_cases h : ∃ a, e a = b
    · obtain ⟨a,rfl⟩ := h
      rw [show row i (e a) = z i a from e.injective.extend_apply _ _ _]
      exact C.sizes _ _
    · unfold row
      rw [Function.extend_apply' _ _ b h]
      exact .inl (by decide)
  · intro x h i j
    funext t
    apply C.code (fun a => x a t) _ i j
    intro a
    simpa only [row,e.injective.extend_apply,z] using h (e (t,a))
  · change (Fintype.card (Fin q → C.Id) : ℝ) = _
    simp [Regular.count]

variable {R : ℝ}

theorem regular_rate (hR : 1 ≤ R) (ha : (R+71)/116 < capacity (Ak 2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (β : Type) [Fintype β], ∃ D : Regular β, c*R^(Fintype.card β) ≤ D.count := by
  have hr := one_pos.trans_le hR
  obtain ⟨ι,α,_,_,w,hn,hw,h⟩ := priced_code hr.le ha
  obtain ⟨C,hC⟩ := lift hw
  refine ⟨(R^Fintype.card α)⁻¹, by positivity, ?_⟩
  intro β _
  let q := Fintype.card β / Fintype.card α
  obtain ⟨D,hD⟩ := repeat_code (β := β) C q (Nat.div_mul_le_self _ _)
  refine ⟨D,?_⟩
  rw [hD,hC,inv_mul_le_iff₀ (by positivity)]
  have hn' : Fintype.card β ≤ Fintype.card α * (q+1) := (Nat.lt_mul_div_succ _ hn).le
  apply (pow_le_pow_right₀ hR hn').trans
  rw [pow_mul,pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity)

end Four
end Shannon.Petals
