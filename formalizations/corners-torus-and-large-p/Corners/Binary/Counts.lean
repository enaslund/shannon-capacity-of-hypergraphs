module

public import Corners.Coding.Types
public import Mathlib.Data.Fintype.Perm

/-!
# Exact types without Stirling's formula

At integer expected counts the multinomial mass is largest at the mean.
This costs just the number of possible histograms.
-/

@[expose] public section
noncomputable section
namespace Corners.Binary
open Coding Equiv Fintype Finset
open scoped Classical

variable {A : Type} [Fintype A] {s : ℕ}

def words (u : Fin s → A) := univ.filter fun v => hist v = hist u

lemma same {u : Fin s → A} (v : ↥(words u)) : hist v.val = hist u :=
  (mem_filter.mp v.property).2

/-- A permutation with a prescribed output word is a bijection on each fiber. -/
lemma count (u : Fin s → A) :
    (words u).card * ∏ a, (hist u a).val.factorial = s.factorial := by
  let f (e : Perm (Fin s)) : ↥(words u) :=
    ⟨u ∘ e, mem_filter.mpr ⟨mem_univ _, funext fun a => Fin.ext <|
      card_congr (e.subtypeEquiv (q := fun i => u i = a) fun _ => Iff.rfl)⟩⟩
  let E (v : ↥(words u)) : {e // f e = v} ≃
      (∀ a, {i // v.val i = a} ≃ {i // u i = a}) :=
    { toFun := fun e a => e.val.subtypeEquiv fun i => by
        change v.val i = a ↔ (f e.val).val i = a
        rw [e.property]
      invFun := fun p => ⟨ofFiberEquiv p,Subtype.ext <| funext (ofFiberEquiv_map p)⟩
      left_inv := fun _ => Subtype.ext <| Equiv.ext fun _ => rfl
      right_inv := fun p => by
        funext a
        apply Equiv.ext
        rintro ⟨i, rfl⟩
        rfl }
  have e (v : ↥(words u)) : Fintype.card {e // f e = v} = ∏ a, (hist u a).val.factorial := by
    rw [card_congr (E v),Fintype.card_pi]
    refine prod_congr rfl fun a _ => ?_
    let b : {i // v.val i = a} ≃ {i // u i = a} := Fintype.equivOfCardEq (congrArg Fin.val (congrFun (same v) a))
    rw [Fintype.card_equiv b,← same v]
    rfl
  have h := card_congr (sigmaFiberEquiv f)
  simpa [Fintype.card_sigma,e,card_perm] using h

lemma mode (t k : ℕ) : t^k * t.factorial ≤ t^t * k.factorial := by
  rcases le_total t k with h|h
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih =>
      rw [pow_succ,Nat.factorial_succ,mul_right_comm,← mul_assoc, mul_right_comm _ (k+1)]
      exact Nat.mul_le_mul ih (by omega)
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k h ih =>
      apply Nat.le_of_mul_le_mul_right _ (show 0 < k+1 by omega)
      rw [pow_succ, Nat.factorial_succ] at ih
      nlinarith [Nat.mul_le_mul_left (t^k*t.factorial) h]

lemma prod_hist (u : Fin s → A) (B : A → ℕ) :
    ∏ i, B (u i) = ∏ a, B a ^ (hist u a).val := by
  rw [← Fintype.prod_fiberwise' u B]
  simp [hist]

lemma maximum (u v : Fin s → A) :
    (words v).card * (∏ i, (hist u (v i)).val) ≤ (words u).card * (∏ i, (hist u (u i)).val) := by
  have h := Finset.prod_le_prod (s := univ) fun a _ => mode (hist u a).val (hist v a).val
  simp only [prod_mul_distrib] at h
  rw [prod_hist v (fun a => (hist u a).val),prod_hist u (fun a => (hist u a).val)]
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos s)
  conv_lhs => rw [← count u]
  conv_rhs => rw [← count v]
  exact (by convert Nat.mul_le_mul_left ((words u).card * (words v).card) h using 1 <;> ring)

lemma sum_words {B : Type} [Fintype B] (w : B → ℕ) :
    (∑ b, w b)^s = ∑ v : Fin s → B, ∏ i, w (v i) := by
  simpa using Fintype.prod_sum (fun (_ : Fin s) (b : B) => w b)

lemma lower (u : Fin s → A) :
    (∑ a, (hist u a).val)^s ≤
      (s+1)^Fintype.card A * ((words u).card * ∏ i, (hist u (u i)).val) := by
  let W (v : Fin s → A) := ∏ i, (hist u (v i)).val
  rw [sum_words (fun a => (hist u a).val), ← sum_fiberwise univ hist W]
  apply le_trans (b := ∑ _ : A → Fin (s+1), (words u).card * W u)
  · refine sum_le_sum fun a _ => ?_
    by_cases h : ∃ v : Fin s → A, hist v = a
    · obtain ⟨v,rfl⟩ := h
      change (∑ t ∈ words v, W t) ≤ _
      apply le_trans _ (maximum u v)
      rw [← smul_eq_mul,← sum_const]
      exact le_of_eq <| sum_congr rfl fun _ ht =>
        hist_prod (mem_filter.mp ht).2 (fun a => (hist u a).val)
    · simp [show univ.filter (fun v : Fin s → A => hist v = a) = ∅ by
        ext v; simp [not_exists.mp h v]]
  · simp [W]

end Corners.Binary
