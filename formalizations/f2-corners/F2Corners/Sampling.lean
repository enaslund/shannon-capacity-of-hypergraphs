module

public import F2Corners.Types
public import Mathlib.Algebra.Group.Fin.Basic

/-!
# Two finite averaging arguments

We count the unfavorable choices directly. A surjective additive map
has equal-sized fibers. We use this for ordinary random functions and
for binary matrices.
-/

@[expose] public section
noncomputable section
namespace F2Corners

open scoped Classical
open Fintype

variable {I Ω A B : Type}

/-- At most one choice in k has property p. -/
def Rare [Fintype Ω] (k : ℕ) (p : Ω → Prop) : Prop :=
  k * Nat.card {w // p w} ≤ card Ω

namespace Rare
variable [Fintype Ω] {k l : ℕ} {p q : Ω → Prop}

lemma mono (h : Rare k p) (hl : l ≤ k) (hq : ∀ w, q w → p w) : Rare l q := by
  unfold Rare at *
  rw [Nat.card_eq_fintype_card] at h ⊢
  exact (Nat.mul_le_mul hl (Fintype.card_subtype_mono q p hq)).trans h

lemma empty (h : ∀ w, ¬p w) : Rare k p := by
  simp [Rare, Nat.card_eq_fintype_card, h]

lemma or (hp : Rare 4 p) (hq : Rare 4 q) : Rare 2 (fun w => p w ∨ q w) := by
  have h : card {w // p w ∨ q w} ≤ card {w // p w} + card {w // q w} := by
    simp only [card_subtype, Finset.filter_or]
    exact Finset.card_union_le _ _
  simp only [Rare, Nat.card_eq_fintype_card] at hp hq ⊢
  omega

lemma any [Fintype I] (p : I → Ω → Prop) (h : ∀ i, Rare (k * card I) (p i)) :
    Rare k (fun w => ∃ i, p i w) := by
  unfold Rare at *
  simp only [Nat.card_eq_fintype_card] at h ⊢
  have le : card {w // ∃ i, p i w} ≤ ∑ i, card {w // p i w} := by
    rw [← card_sigma]
    exact Fintype.card_le_of_injective (fun w : {w // ∃ i, p i w} =>
      (⟨w.property.choose, w.val, w.property.choose_spec⟩ : Σ i, {w // p i w}))
      fun _ _ he => Subtype.ext (congrArg (fun x => x.2.val) he)
  by_cases hi : 0 < card I
  · apply Nat.le_of_mul_le_mul_left _ hi
    calc
      _ ≤ card I * (k * ∑ i, card {w // p i w}) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)
      _ = ∑ i, k * card I * card {w // p i w} := by
        rw [← Finset.mul_sum]; ring
      _ ≤ ∑ _ : I, card Ω := Finset.sum_le_sum fun i _ => h i
      _ = _ := by simp
  · have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hi)
    simp

/-- Some choice works for at least half the elements of S. -/
lemma keep [Nonempty Ω] (S : Finset I) (p : I → Ω → Prop) (h : ∀ i, Rare 2 (p i)) :
    ∃ w : Ω, ∃ T ⊆ S, S.card ≤ 2 * T.card ∧ ∀ i ∈ T, ¬p i w := by
  have hav : (∑ w, 2 * (S.filter fun i => p i w).card) ≤ ∑ _ : Ω, S.card := by
    simp only [← Finset.mul_sum, Finset.card_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    calc
      _ ≤ ∑ _ ∈ S, card Ω := Finset.sum_le_sum fun i _ => by
        simpa only [Rare, Nat.card_eq_fintype_card, card_subtype, Finset.card_filter] using h i
      _ = _ := by simp [mul_comm]
  obtain ⟨w, _, hw⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hav
  refine ⟨w, S.filter fun i => ¬p i w, Finset.filter_subset _ _, ?_,
    fun _ hi => (Finset.mem_filter.mp hi).2⟩
  have := Finset.card_filter_add_card_filter_not (s := S) (fun i => p i w)
  omega

lemma kernel [AddCommGroup Ω] [Fintype A] [AddCommGroup A] (g : Ω → A)
    (add : ∀ x y, g (x + y) = g x + g y) (onto : Function.Surjective g) :
    Rare (card A) (fun w => g w = 0) := by
  have h (a : A) : card {w // g w = a} = card {w // g w = 0} := by
    obtain ⟨b, hb⟩ := onto a
    symm
    apply card_congr
    refine (Equiv.addRight b).subtypeEquiv fun w => ?_
    change g w = 0 ↔ g (w+b) = a
    rw [add, hb, add_eq_right]
  have t := card_congr (Equiv.sigmaFiberEquiv g)
  rw [card_sigma] at t
  unfold Rare
  rw [Nat.card_eq_fintype_card]
  exact le_of_eq (by simpa [h] using t)

end Rare

private lemma collision [Fintype A] [AddCommGroup A] [Fintype B] [AddCommGroup B]
    [Fintype I] (f : A → B) (hadd : ∀ x y, f (x+y) = f x + f y) (h : Function.Surjective f)
    {x y : I} (hne : x ≠ y) :
    Rare (card B) (fun g : I → A => f (g x) = f (g y)) := by
  refine (Rare.kernel (fun g : I → A => f (g x) - f (g y)) ?_ ?_).mono le_rfl
    (fun _ he => sub_eq_zero.mpr he)
  · intro a b
    simp only [Pi.add_apply, hadd, add_sub_add_comm]
  · intro z
    obtain ⟨a, ha⟩ := h z
    obtain ⟨b, hb⟩ := h 0
    exact ⟨fun i => if i = x then a else b, by simp [hne.symm, ha, hb]⟩

private lemma pigeonhole [Fintype A] [Nonempty A] (S : Finset I) (f : I → A) :
    ∃ T ⊆ S, S.card ≤ card A * T.card ∧ ∀ i ∈ T, ∀ j ∈ T, f i = f j := by
  have h : (∑ _ : A, S.card) ≤ ∑ a : A, card A * (S.filter fun i => f i = a).card := by
    rw [← Finset.mul_sum, Finset.sum_card_fiberwise_eq_card_filter S Finset.univ f]
    simp
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨_, Finset.filter_subset _ _, ha, fun _ hi _ hj =>
    (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm⟩

/-- The other two symbol strings and any selected string on this axis
can only be assembled in the original way. The assembled word j need
not itself be selected. -/
def Isolated (s : I → A) (p : I → B) (T : Finset I) : Prop :=
  ∀ i ∈ T, ∀ k ∈ T, ∀ j, p j = p i → s j = s k → s i = s k

/-- The record r can be decoded given c. -/
def Reads {C : Type} (s : I → A) (c : I → B) (r : I → C) (T : Finset I) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, c i = c j → r i = r j → s i = s j

/-- Give each symbol string a pair of independent indices. The first
separates rivals on a fixed pair of other axes, and the two together
separate symbols of the same color. Fixing the first index leaves just
the second to be recorded. -/
lemma thin {C : Type} [Fintype I] [Fintype A] (s : I → A) (p : I → B) (c : A → C)
    (S : Finset I) {R N : ℕ} (hR : 0 < R)
    (hp : ∀ i, card {j // p j = p i} ≤ R) (hc : ∀ x, card {y // c y = c x} ≤ N) :
    ∃ T ⊆ S, ∃ r : I → Fin (N/R + 1), S.card ≤ 8 * R * T.card ∧
      Isolated s p T ∧ Reads s (c ∘ s) r T := by
  let P := Fin (4 * R)
  let Q := Fin (N / R + 1)
  have : NeZero (4 * R) := ⟨by omega⟩
  let bad₁ (i : I) (g : A → P × Q) :=
    ∃ j : {j // p j = p i}, s j.val ≠ s i ∧ (g (s j.val)).1 = (g (s i)).1
  let bad₂ (i : I) (g : A → P × Q) :=
    ∃ a : {a // c a = c (s i)}, a.val ≠ s i ∧ g a.val = g (s i)
  have rare₁ (i : I) : Rare 4 (bad₁ i) := by
    apply Rare.any
    intro j
    by_cases hj : s j.val = s i
    · exact Rare.empty (by simp [hj])
    apply (collision (A := P × Q) Prod.fst (fun _ _ => rfl)
      (fun b => ⟨(b, 0), rfl⟩) hj).mono _ (fun _ h => h.2)
    simpa only [P, card_fin] using Nat.mul_le_mul_left 4 (hp i)
  have rare₂ (i : I) : Rare 4 (bad₂ i) := by
    apply Rare.any
    intro j
    by_cases hj : j.val = s i
    · exact Rare.empty (by simp [hj])
    apply (collision (A := P × Q) id (fun _ _ => rfl)
      Function.surjective_id hj).mono _ (fun _ h => h.2)
    rw [card_prod, card_fin, card_fin, mul_assoc]
    exact Nat.mul_le_mul_left 4 ((hc _).trans (Nat.lt_mul_div_succ N hR).le)
  obtain ⟨g, S', hs, hsize, good⟩ := Rare.keep S (fun i g => bad₁ i g ∨ bad₂ i g)
    fun i => (rare₁ i).or (rare₂ i)
  obtain ⟨T, ht, hT, hfix⟩ := pigeonhole S' fun i => (g (s i)).1
  refine ⟨T, ht.trans hs, fun i => (g (s i)).2, ?_, ?_, ?_⟩
  · rw [show 8 * R * T.card = 2 * (card P * T.card) by rw [card_fin]; ring]
    exact hsize.trans (Nat.mul_le_mul_left _ hT)
  · intro i hi k hk j hj he
    by_contra h
    apply good i (ht hi)
    exact Or.inl ⟨⟨j, hj⟩, he.symm ▸ Ne.symm h, he.symm ▸ hfix k hk i hi⟩
  · intro i hi j hj he hr
    by_contra h
    apply good j (ht hj)
    exact Or.inr ⟨⟨s i, he⟩, h, Prod.ext (hfix i hi j hj) hr⟩

variable {K : Type} [Fintype K] {m : ℕ}

/-- Multiply a bit string by a matrix whose columns are L. -/
def image (L : K → Bits (Fin m)) (v : Bits K) : Bits (Fin m) := ∑ k, v k • L k

lemma image_add (L : K → Bits (Fin m)) (v w : Bits K) :
    image L (v+w) = image L v + image L w := by
  simp only [image, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private lemma linear_collision {v w : Bits K} (hne : v ≠ w) :
    Rare (2 ^ m) (fun L : K → Bits (Fin m) => image L v = image L w) := by
  have hc : card (Bits (Fin m)) = 2 ^ m := by simp [Bits, Bit, ZMod.card]
  let g (L : K → Bits (Fin m)) := image L (v-w)
  apply (Rare.kernel g ?_ ?_).mono hc.ge
  · intro L h
    dsimp only [g]
    have := image_add L (v-w) w
    rw [sub_add_cancel, h] at this
    exact add_right_cancel (this.symm.trans (zero_add _).symm)
  · intro a b
    simp only [g, image, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  · intro z
    obtain ⟨i, hi⟩ : ∃ i, (v-w) i ≠ 0 := by
      by_contra! h
      exact hne (sub_eq_zero.mp (funext h))
    have hone : (v-w) i = 1 := (show ∀ a : Bit, a ≠ 0 → a = 1 by decide) _ hi
    refine ⟨fun j => if j = i then z else 0, ?_⟩
    unfold g image
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, hone, one_smul]
    · intro j _ hj
      simp [hj]
    · simp

/-- A common linear map separates at least half the desired fillings
from all alternatives with the same prefix. -/
lemma compress [Fintype A] (s : I → A) (p : A → B) (raw : A → Bits K)
    (inj : Function.Injective raw) (S : Finset I)
    (h : ∀ a, 2 * card {b // p b = p a} ≤ 2 ^ m) :
    ∃ (L : K → Bits (Fin m)) (T : Finset I), T ⊆ S ∧ S.card ≤ 2 * T.card ∧
      Reads s (p ∘ s) (fun i => image L (raw (s i))) T := by
  let bad (i : I) (L : K → Bits (Fin m)) :=
    ∃ b : {b // p b = p (s i)}, b.val ≠ s i ∧ image L (raw b.val) = image L (raw (s i))
  have hr (i : I) : Rare 2 (bad i) := by
    apply Rare.any
    intro b
    by_cases he : b.val = s i
    · exact Rare.empty (by simp [he])
    exact (linear_collision (inj.ne he)).mono (h _) (fun _ he => he.2)
  obtain ⟨L, T, ht, hn, hg⟩ := Rare.keep S bad hr
  refine ⟨L, T, ht, hn, ?_⟩
  intro i _ j hj he hx
  by_contra hne
  exact hg j hj ⟨⟨s i, he⟩, hne, hx⟩

end F2Corners
