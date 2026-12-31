module

public import Shannon.ChainTerminal

@[expose] public section

/-!
# The binomial law of the outside size

In a one-exception word the outside axes are exactly its zeros.
The other letters are equiprobable, so averaging a rank-dependent
credit requires one more application of the binomial averaging operator.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {ρ : Fin n → ℝ}

def zeros (x : Word (Fin n)) := (Finset.univ.filter (x · = 0)).card

lemma size_eq {x : Word (Fin n)} (h : single x) :
    outsideSize (Fin n) (ones x).card = zeros x := by
  obtain ⟨i,hi⟩ := h
  have e : (ones x).card + zeros x + 1 = n := by
    have one : 1 = ∑ j : Fin n, if x j = 2 then 1 else (0 : ℕ) := by simp [hi]
    unfold zeros ones
    conv_lhs => rhs; rw [one]
    rw [Finset.card_filter,Finset.card_filter,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    have e : ∀ b : Fin 3, (if b=1 then 1 else 0) + (if b=0 then 1 else 0) +
        (if b=2 then 1 else 0) = (1 : ℕ) := by decide
    refine Eq.trans (b := ∑ _ : Fin n, (1 : ℕ)) ?_ (by simp)
    exact Finset.sum_congr rfl fun j _ => e (x j)
  rw [outsideSize,Fintype.card_fin]
  omega

def piece (ρ : Fin n → ℝ) (P : Word (Fin n) → Prop) (z : ℕ → ℝ) :=
  ∑ i ∈ Finset.univ.filter P, z (zeros i) * mass ρ i

lemma cons_sum (ρ : Fin (n+1) → ℝ) (P : Word (Fin (n+1)) → Prop)
    (z : ℕ → ℝ) :
    piece ρ P z = ∑ i : Fin 3, digit (ρ 0) i *
      piece (fun j => ρ j.succ) (fun x => P (Fin.cons i x)) (fun t => z ((if i=0 then 1 else 0)+t)) := by
  let e := Fin.consEquiv (n := n) fun _ => Fin 3
  rw [piece,Finset.sum_filter,← Fintype.sum_equiv e (fun a => if P (e a) then
    z (zeros (e a)) * mass ρ (e a) else 0) _ (fun _ => rfl),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [piece,Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have r : zeros (e (i,x)) = (if i=0 then 1 else 0) + zeros x := by
    unfold zeros; rw [Finset.card_filter,Finset.card_filter,Fin.sum_univ_succ]
    simp [e]
  have m : mass ρ (e (i,x)) = digit (ρ 0) i * mass (fun j => ρ j.succ) x := by
    simp [mass,e,Fin.prod_univ_succ]
  rw [r,m,mul_ite,mul_zero,mul_left_comm]
  rfl

private lemma pair_mass (ρ : Fin n → ℝ) (z : ℕ → ℝ) : piece ρ binary z = bin n z := by
  induction n generalizing z with
  | zero =>
    have h : (fun x : Word (Fin 0) => z (zeros x) * mass ρ x) = fun _ => z 0 := by
      funext x; simp [zeros,mass]
    unfold piece
    rw [h]
    simp [binary,bin,Word]
  | succ n ih =>
    rw [cons_sum,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one,bin]
    have e (i : Fin 3) : (fun x : Word (Fin n) => binary (Fin.cons i x)) = fun x =>
        i ≠ 2 ∧ binary x := by
      funext x; simp [binary,Fin.forall_fin_succ]
    have empty (ρ : Fin n → ℝ) (z : ℕ → ℝ) : piece ρ (fun _ => False) z = 0 := by simp [piece]
    norm_num [e,digit,empty,add_comm 1,ih]
    ring

lemma tip_mass (ρ : Fin (n+1) → ℝ) (z : ℕ → ℝ) :
    piece ρ single z = bin n z * ∑ i, ρ i := by
  have step (m : ℕ) (ρ : Fin (m+1) → ℝ) (z : ℕ → ℝ) :
      let r (j : Fin m) := ρ j.succ
      piece ρ single z = 1/2 * piece r single (fun i => z (i+1)) +
        1/2 * piece r single z + ρ 0 * bin m z := by
    have e (i : Fin 3) : (fun x : Word (Fin m) => single (Fin.cons i x)) = fun x =>
        (i=2 ∧ binary x) ∨ (i ≠ 2 ∧ single x) := by
      funext x
      simp only [single,binary,Fin.exists_fin_succ,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,
        Fin.succ_ne_zero,Fin.succ_inj,(fun k : Fin m => Ne.symm (Fin.succ_ne_zero k)),exists_and_left,iff_false,iff_true,ne_eq,eq_self]
    rw [cons_sum,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
    norm_num [e,digit,add_comm 1,pair_mass]
    ring
  induction n generalizing z with
  | zero =>
    have p (r : Fin 0 → ℝ) (z : ℕ → ℝ) : piece r single z = 0 := by simp [piece,single]
    rw [step,Fin.sum_univ_one]
    simp [p,mul_comm]
  | succ n ih =>
    rw [step,Fin.sum_univ_succ]
    rw [ih,ih,bin]
    ring

theorem mixed_product (V : Global cap) {j : ℕ} {D : ℕ → ℝ}
    (H : ∀ k, Input (Ambient (Fin (n+1)) j) V k j (D k)) (hj : 1 ≤ j)
    (ρ : Fin (n+1) → ℝ) (hρ : ∀ i, 0 ≤ ρ i) :
    capacity C3 / 3 * S V (bin n (gain V D j) * (∑ i, ρ i) + rate V * lower j) (1-upper j) ≤
      ∏ i, K V (1/2) (1/2) (ρ i) := by
  have hw (x) : 0 ≤ mass ρ x := Finset.prod_nonneg fun i _ => digit_nonneg (hρ _) _
  have p := weighted H hj hw
  have e : ∑ x ∈ Finset.univ.filter single, earned V D j (mass ρ) x =
      piece ρ single (gain V D j) := by
    exact Finset.sum_congr rfl fun x hx => by rw [earned,size_eq (Finset.mem_filter.mp hx).2]
  rw [e,tip_mass,binary_sum,mul_one,mul_one] at p
  exact p.trans (Layer.product V _ ρ hρ)

end Shannon.Layer.Active.Chain
