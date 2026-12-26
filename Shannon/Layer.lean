module

public import Shannon.LayerResidue

@[expose] public section

/-!
# The one-exception inequality

The factors may have different exceptional weights. Applying the
quotient to their product and cyclically averaging the residue prices
gives the bound in terms of the sum of those weights.
-/

noncomputable section

namespace Shannon.Layer

open Tensor Target Flags
open scoped Classical

variable (V : Global cap) {g : ℝ} (hg : 0 ≤ g) (H : FlagBound V g)

private lemma cyclic (v : Fin 3 → ℝ) (a : Fin 3) :
    ternary.price V (fun i => v (i+a)) ≤ ternary.price V v := by
  by_cases h : ∃ i, 0 < v (i+a)
  · obtain ⟨i,hi⟩ := h
    rw [ternary.eq V ⟨i,hi⟩,ternary.eq V ⟨i+a,hi⟩]
    exact V.transport _ _ ⟨fun (j : Fin 3) => j+a,fun j k l => (show ∀ a j k l : Fin 3,
      C3 (j+a) (k+a) (l+a) → C3 j k l by unfold C3; decide) a j k l,fun _ => rfl⟩
  · rw [Model.price,dite_eq_right h]
    exact ternary.nonneg _ _

private lemma average (v : Fin 3 → ℝ) (hv : ∀ i, 0 ≤ v i) :
    capacity C3 / 3 * (∑ i, v i) ≤ ternary.price V v := by
  let r := ∑ i, v i
  have h₁ := ternary.combine V (u := v) (v := fun i => v (i+1))
    (w := fun i => v i + v (i+1)) hv (fun i => hv _) (fun i => le_rfl)
  have h₂ := ternary.combine V (u := fun i => v i + v (i+1)) (v := fun i => v (i+2))
    (w := fun _ => r) (fun i => add_nonneg (hv _) (hv _)) (fun i => hv _) (by
      intro i
      have e : r = v 0 + v 1 + v 2 := by simp [r,Fin.sum_univ_succ,add_assoc]
      rw [e]
      fin_cases i
      · exact le_rfl
      · change _ ≤ v 1 + v 2 + v 0
        linarith
      · change _ ≤ v 2 + v 0 + v 1
        linarith)
  have h₃ : ternary.price V (fun _ => r) = r * capacity C3 := by
    have p : ternary.price V ![1,1,1] = capacity C3 := by
      rw [ternary.eq V ⟨0,by norm_num⟩]
      exact exact_cap V
    have hr : 0 ≤ r := Finset.sum_nonneg fun i _ => hv i
    rw [← p,← ternary.scale V _ hr]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [h₃] at h₂
  change capacity C3 / 3 * r ≤ _
  linarith only [h₁,h₂,cyclic V v 1,cyclic V v 2]

private lemma sum_sun (x y : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    S V (∑ i, x i) (∑ i, y i) ≤ ∑ i, S V (x i) (y i) := by
  have add {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      S V (a+c) (b+d) ≤ S V a b + S V c d := by
    apply ordered.combine V
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> assumption
    · intro i; fin_cases i <;> exact le_rfl
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,add_zero,Fin.succ_zero_eq_one]
  exact (add (hx _) (hy _) (add_nonneg (hx _) (hx _))
    (add_nonneg (hy _) (hy _))).trans (add_le_add le_rfl (add (hx _) (hy _) (hx _) (hy _)))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem weighted_of_rank {η : ℝ} (hη : 0 ≤ η) (R : RankBound V η)
    (w : Word ι → ℝ) (hw : ∀ x, 0 ≤ w x) :
    capacity C3 / 3 * S V (η * ∑ x ∈ Finset.univ.filter single, w x)
      (∑ x ∈ Finset.univ.filter binary, w x) ≤ (words ι).price V w := by
  let x (a : Fin 3) := η * ∑ i ∈ byRes single a, w i
  let y (a : Fin 3) := ∑ i ∈ byRes binary a, w i
  have hx (a : Fin 3) : 0 ≤ x a :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hw i)
  have hy (a : Fin 3) : 0 ≤ y a := Finset.sum_nonneg fun i _ => hw i
  have h := sum_sun V x y hx hy
  have ex : ∑ a, x a = η * ∑ i ∈ Finset.univ.filter single, w i := by
    unfold x byRes
    rw [← Finset.mul_sum,Finset.sum_fiberwise]
  have ey : ∑ a, y a = ∑ i ∈ Finset.univ.filter binary, w i :=
    Finset.sum_fiberwise _ res _
  rw [← ex,← ey]
  refine (mul_le_mul_of_nonneg_left h ?_).trans ((average V
    (fun i => S V (x i) (y i)) (fun i => ordered.nonneg V _)).trans (by_residues_of_rank V w hw hη R))
  exact div_nonneg (zero_le_one.trans (one_le_capacity C3_diag)) (by norm_num)

include hg H in
theorem weighted (w : Word ι → ℝ) (hw : ∀ x, 0 ≤ w x) :
    capacity C3 / 3 * S V (7*g/8 * ∑ x ∈ Finset.univ.filter single, w x)
      (∑ x ∈ Finset.univ.filter binary, w x) ≤ (words ι).price V w :=
  weighted_of_rank V (η := 7*g/8) (by positivity)
    (by intro ι β _ _ _ G w hw; exact rank_bound V hg H G w hw) w hw

def digit (r : ℝ) : Fin 3 → ℝ := ![1/2,1/2,r]
def mass (ρ : ι → ℝ) (x : Word ι) := ∏ i, digit (ρ i) (x i)

private lemma restricted (ρ : ι → ℝ) (p : ι → Fin 3 → Prop) :
    ∑ x ∈ Finset.univ.filter (fun x => ∀ i, p i (x i)), mass ρ x =
      ∏ i, ∑ j : Fin 3, if p i j then digit (ρ i) j else 0 := by
  rw [Finset.sum_filter,Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split
  · rename_i h
    exact (Finset.prod_ite_of_true (fun i _ => h i) _ _).symm
  · rename_i h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

private lemma binary_sum (ρ : ι → ℝ) :
    ∑ x ∈ Finset.univ.filter binary, mass ρ x = 1 := by
  unfold binary
  refine Eq.trans ?_ ((restricted ρ (fun _ j => j ≠ 2)).trans ?_)
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x
    simp
  apply Finset.prod_eq_one
  intro i _
  norm_num [digit,Fin.sum_univ_succ]

private lemma single_sum (ρ : ι → ℝ) :
    ∑ x ∈ Finset.univ.filter single, mass ρ x = ∑ i, ρ i := by
  let t (a : ι) := Finset.univ.filter (fun x : Word ι => ∀ i, x i = 2 ↔ i = a)
  have e : Finset.univ.filter single = Finset.univ.biUnion t := by
    ext x
    simp [single,t]
  have disj : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint t := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro x hi hj
    exact hij (((Finset.mem_filter.mp hj).2 i).mp (((Finset.mem_filter.mp hi).2 i).mpr rfl))
  rw [e,Finset.sum_biUnion disj]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold t
  refine Eq.trans ?_ ((restricted ρ (fun i j => j = 2 ↔ i = a)).trans ?_)
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x
    simp
  rw [Fintype.prod_eq_single a]
  · norm_num [digit,Fin.sum_univ_succ]
  · intro i hi
    norm_num [digit,Fin.sum_univ_succ,hi]

omit [DecidableEq ι] in
private lemma positive_mass (ρ : ι → ℝ) : ∃ x, 0 < mass ρ x :=
  ⟨fun _ => 0, Finset.prod_pos fun _ _ => by norm_num [digit]⟩

private lemma digit_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin 3) : 0 ≤ digit ρ i := by
  fin_cases i <;> norm_num [digit]
  exact hρ

private lemma product (n : ℕ) (ρ : Fin n → ℝ) (hρ : ∀ i, 0 ≤ ρ i) :
    (words (Fin n)).price V (mass ρ) ≤ ∏ i, K V (1/2) (1/2) (ρ i) := by
  induction n with
  | zero =>
    exact ((words (Fin 0)).upper V (w := mass ρ) (by simp [mass])).trans (by simp [mass])
  | succ n ih =>
    let b (i : Fin n) := ρ i.succ
    let X := ternary.graph (digit (ρ 0)) ⟨0,by norm_num [digit]⟩
    let Y := (words (Fin n)).graph (mass b) (positive_mass b)
    let Z := (words (Fin (n+1))).graph (mass ρ) (positive_mass ρ)
    have h : V.val Z ≤ V.val (Signed.product X Y) := by
      refine V.transport _ _ ⟨fun (x : Word (Fin (n+1))) => (x 0,fun i : Fin n => x i.succ),
        ?_,?_⟩
      · intro x y z he i
        cases i using Fin.cases with
        | zero => exact he.1
        | succ i => exact he.2 i
      · intro x
        change (digit (ρ 0) (x 0)).toNNReal * (mass b (fun i => x i.succ)).toNNReal =
          (mass ρ x).toNNReal
        unfold mass
        rw [Fin.prod_univ_succ (n := n),Real.toNNReal_mul]
        exact digit_nonneg (hρ _) _
    rw [V.multiply X Y (Signed.product X Y) rfl] at h
    rw [Fin.prod_univ_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih b (fun i => hρ i.succ)) (ternary.nonneg V _))
    rw [(words _).eq V (positive_mass ρ),(words _).eq V (positive_mass b),
      K,ternary.eq V ⟨0,by norm_num⟩]
    exact h

/-- The weighted layer bound for arbitrary exceptional weights. -/
theorem unequal_of_weighted {η : ℝ} {n : ℕ}
    (h : ∀ (w : Word (Fin n) → ℝ), (∀ x, 0 ≤ w x) →
      capacity C3 / 3 * S V (η * ∑ x ∈ Finset.univ.filter single, w x)
        (∑ x ∈ Finset.univ.filter binary, w x) ≤ (words (Fin n)).price V w)
    (ρ : Fin n → ℝ) (hρ : ∀ i, 0 ≤ ρ i) :
    capacity C3 / 3 * S V (η * ∑ i, ρ i) 1 ≤ ∏ i, K V (1/2) (1/2) (ρ i) := by
  have hw (x) : 0 ≤ mass ρ x := by
    refine Finset.prod_nonneg fun i _ => ?_
    exact digit_nonneg (hρ _) _
  have h := h (mass ρ) hw
  rw [single_sum,binary_sum] at h
  exact h.trans (product V n ρ hρ)

include hg H in
/-- The weighted layer bound for arbitrary exceptional weights. -/
theorem unequal {n : ℕ} (ρ : Fin n → ℝ) (hρ : ∀ i, 0 ≤ ρ i) :
    capacity C3 / 3 * S V (7*g/8 * ∑ i, ρ i) 1 ≤ ∏ i, K V (1/2) (1/2) (ρ i) :=
  unequal_of_weighted V (η := 7*g/8) (weighted V hg H) ρ hρ

include hg H in
/-- Both the 151-letter return rows and the 172-letter bootstrap. -/
theorem uniform (n : ℕ) :
    capacity C3 / 3 * S V (7*(n:ℝ)*g/128) 1 ≤ ((u V-64)/128)^n := by
  have h := unequal V hg H (n := n) (fun _ => 1/16) (fun _ => by norm_num)
  have scale : K V (1/2) (1/2) (1/16) = (u V - 64)/128 := by
    rw [u,add_sub_cancel_left,eq_div_iff (by norm_num),mul_comm]
    rw [K,K,← ternary.scale V _ (by norm_num : (0:ℝ) ≤ 128)]
    congr 1
    funext i
    fin_cases i <;> norm_num
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.prod_const,scale] at h
  rwa [show 7*(n:ℝ)*g/128 = 7*g/8 * ((n:ℝ) * (1/16)) by ring]
end Shannon.Layer
