module

public import Shannon.TwinMass
public import Shannon.ChainBinomial

@[expose] public section

/-!
# From the two-row test to a bound on the power of the ternary price
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Twin
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y z : Word ι}
attribute [local instance high] choiceEq
variable {a : Fin 3} {A : Rows (Ambient ι j)} {l : Slot ι}


variable {D R : ℕ → ℝ} {w' : Word ι → ℝ}

lemma gain_pos (V : Global cap) {D : ℝ} (hd : 0 ≤ D) : 0 ≤ gain V D 4 := by
  have := normalRate_nonneg V
  norm_num [gain,debit,reserve,dyad]
  linarith

lemma residual_nonneg : 0 ≤ 1-limit := by norm_num [limit,ratio,product,dyad]

lemma marks_nonneg (V : Global cap) : 0 ≤ marksRate V := by
  have := rate_lower V
  norm_num [marksRate,payout,dyad]
  linarith

def amounts (V : Global cap) (D R : ℕ → ℝ) (w : Word ι → ℝ) (a : Fin 3) : Fin 2 → ℝ :=
  ![∑ i ∈ byRes single a, earned V D R w i +
      marksRate V * (∑ i ∈ byRes binary a, w i),
    (1-limit)*(∑ i ∈ byRes binary a, w i)]

lemma residue_amount (H : ∀ k, Inputs (Ambient ι 4) V k (D k) (R k)) (hw : ∀ i, 0 ≤ w' i) (a : Fin 3) :
    ordered.price V (amounts V D R w' a) ≤
      cost V (words ι) w' (Finset.univ.filter fun x => res x = a) := by
  let n := Fintype.card ι+6
  let f (A : Draw (Ambient ι 4) n) := pool V w' a (read A)
  have p : ∀ i, amounts V D R w' a i ≤ 𝔼 A, f A i := by
    intro i
    fin_cases i
    · change ∑ i ∈ byRes single a, earned V D R w' i +
        marksRate V * (∑ i ∈ byRes binary a, w' i) ≤
        𝔼 A : Draw (Ambient ι 4) n, ∑ l : Slot ι, reward V w' a (read A) l.val
      rw [← flags_mass,← marks_mass,Finset.mul_sum,
        ← Finset.sum_add_distrib,Finset.expect_sum_comm]
      exact Finset.sum_le_sum fun l _ => flag_term H hw (by unfold n; omega)
    · exact singleton_term hw le_rfl
  have hf (A i) : 0 ≤ f A i := pool_nonneg _ _ hw _ _ _
  refine (ordered.mono V (fun i => mean_nonneg _ fun A => hf A i) p).trans ?_
  exact (price_mean V ordered f hf).trans
    ((mean_le fun A => pool_price _ _ hw a (read A)).trans (Fintype.expect_const _).le)

lemma amounts_nonneg (H : ∀ k, Inputs (Ambient ι 4) V k (D k) (R k)) (hw : ∀ i, 0 ≤ w' i)
    (a : Fin 3) (i : Fin 2) : 0 ≤ amounts V D R w' a i := by
  have h₂ := Finset.sum_nonneg (s := byRes binary a) fun i _ => hw i
  fin_cases i
  · have h (k : ℕ) : 0 ≤ ordinary V D R k :=
      add_nonneg (mul_nonneg (by norm_num) (gain_pos V ((H k).basic 1 le_rfl).pos))
        (mul_nonneg (by norm_num) (gain_pos V (H k).both.pos))
    exact add_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (h _) (hw i)) (mul_nonneg (marks_nonneg V) h₂)
  · exact mul_nonneg residual_nonneg h₂

theorem weighted (H : ∀ k, Inputs (Ambient ι 4) V k (D k) (R k)) (hw : ∀ i, 0 ≤ w' i) :
    capacity C3 / 3 * S V
      (∑ i ∈ Finset.univ.filter single, earned V D R w' i +
        marksRate V * (∑ i ∈ Finset.univ.filter binary, w' i))
      ((1-limit)*(∑ i ∈ Finset.univ.filter binary, w' i)) ≤
    (words ι).price V w' := by
  let f := amounts V D R w'
  let v (a : Fin 3) := ordered.price V (f a)
  have c : 0 ≤ capacity C3 / 3 :=
    div_nonneg (zero_le_one.trans (one_le_capacity C3_diag)) (by norm_num)
  have hs := price_sum V ordered Finset.univ f (amounts_nonneg H hw)
  have eq : (fun i => ∑ a, f a i) =
      ![∑ i ∈ Finset.univ.filter single, earned V D R w' i +
          marksRate V * (∑ i ∈ Finset.univ.filter binary, w' i),
        (1-limit)*(∑ i ∈ Finset.univ.filter binary, w' i)] := by
    funext i
    fin_cases i <;> simp [f,amounts,byRes,Finset.sum_add_distrib,
      ← Finset.mul_sum,Finset.sum_fiberwise]
  rw [eq] at hs
  refine (mul_le_mul_of_nonneg_left hs c).trans ((average V v
    (fun _ => ordered.nonneg V _)).trans ?_)
  rw [← cost_univ V (words ι) w']
  refine quotient V _ _ ternary _ (fun a => Finset.univ.filter fun x => res x = a) v hw
    (fun _ => Finset.subset_univ _) ?_ (residue_amount H hw)
  intro i k l x y z hx hy hz e
  rw [← (Finset.mem_filter.mp hx).2,← (Finset.mem_filter.mp hy).2,← (Finset.mem_filter.mp hz).2]
  exact residue_line e

theorem mixed_product (V : Global cap) {D R : ℕ → ℝ}
    (H : ∀ k, Inputs (Ambient (Fin (n+1)) 4) V k (D k) (R k))
    (ρ : Fin (n+1) → ℝ) (hρ : ∀ i, 0 ≤ ρ i) :
    capacity C3 / 3 * S V (bin n (ordinary V D R) * (∑ i, ρ i) + marksRate V) (1-limit) ≤
      ∏ i, K V (1/2) (1/2) (ρ i) := by
  have hw (x) : 0 ≤ mass ρ x := Finset.prod_nonneg fun i _ => digit_nonneg (hρ _) _
  have p := weighted H hw
  have e : ∑ x ∈ Finset.univ.filter single, earned V D R (mass ρ) x =
      piece ρ single (ordinary V D R) := by
    exact Finset.sum_congr rfl fun x hx => by rw [earned,size_eq (Finset.mem_filter.mp hx).2]
  rw [e,tip_mass,binary_sum,mul_one,mul_one] at p
  exact p.trans (Layer.product V _ ρ hρ)


end Shannon.Layer.Active.Chain.Twin
