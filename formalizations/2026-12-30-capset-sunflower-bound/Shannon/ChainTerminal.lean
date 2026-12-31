module

public import Shannon.ChainMass

@[expose] public section

/-!
# Paying for a ternary position with promoted binary words

Summing the residue bounds gives a single ordered gate. The first
argument contains both the retained exceptional mass and the credit
for promotions. The second contains only the remaining binary mass.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r : ℕ} {g : ℝ}


variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y z : Word ι}

attribute [local instance high] choiceEq
variable {a : Fin 3} {A : Rows (Ambient ι j)}


variable {D : ℕ → ℝ} {w' : Word ι → ℝ}

lemma kept_nonneg {D : ℝ} (V : Global cap) (j : ℕ) (hD : 0 ≤ D) : 0 ≤ D-loss V D j := by
  have he : dyad (j+4) ≤ 1/2 := by rw [dyad_succ]; linarith [dyad_le (j+3)]
  rw [sub_nonneg,loss,mul_sub]
  have hn := mul_nonneg (show 0 ≤ 1-2*dyad (j+4) by linarith)
    (div_nonneg (div_nonneg (slope_nonneg V) (by norm_num : (0:ℝ) ≤ 2)) (divisor (j+3)).le)
  refine le_trans (sub_le_self _ (mul_nonneg (dyad_pos _).le hn)) ?_
  rw [reserve,← mul_div_assoc,div_le_iff₀ (divisor (j+3))]
  rw [mul_comm D]
  exact mul_le_mul_of_nonneg_right (by linarith) hD

lemma upper_lt (j : ℕ) : upper j < 1 := by
  unfold upper share
  refine lt_of_le_of_lt (mul_le_of_le_one_right (dyad_pos _).le (product_le _ _)) ?_
  exact sub_pos.mp (divisor _)

lemma lower_nonneg (hj : 1 ≤ j) : 0 ≤ lower j := by
  obtain _|j := j
  · omega
  exact mul_nonneg (dyad_pos _).le (sub_nonneg.mpr (by rw [dyad_succ]; linarith [dyad_le j]))

lemma amounts_nonneg (H : ∀ k, Input (Ambient ι j) V k j (D k)) (hj : 1 ≤ j) (hw : ∀ i, 0 ≤ w' i)
    (a : Fin 3) (i : Fin 2) : 0 ≤ amounts V D j w' a i := by
  have h₂ := Finset.sum_nonneg (s := byRes binary a) fun i _ => hw i
  fin_cases i
  · exact add_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (kept_nonneg V _ (H _).pos) (hw i)) (mul_nonneg
      (mul_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1/4) (rate_lower V)) (lower_nonneg hj)) h₂)
  · exact mul_nonneg (sub_nonneg.mpr (upper_lt j).le) h₂

theorem weighted (H : ∀ k, Input (Ambient ι j) V k j (D k)) (hj : 1 ≤ j) (hw : ∀ i, 0 ≤ w' i) :
    capacity C3 / 3 * S V
      (∑ i ∈ Finset.univ.filter single, earned V D j w' i +
        rate V * lower j * (∑ i ∈ Finset.univ.filter binary, w' i))
      ((1-upper j)*(∑ i ∈ Finset.univ.filter binary, w' i)) ≤
    (words ι).price V w' := by
  let f := amounts V D j w'
  let v (a : Fin 3) := ordered.price V (f a)
  have c : 0 ≤ capacity C3 / 3 :=
    div_nonneg (zero_le_one.trans (one_le_capacity C3_diag)) (by norm_num)
  have hs := price_sum V ordered Finset.univ f (amounts_nonneg H hj hw)
  have eq : (fun i => ∑ a, f a i) =
      ![∑ i ∈ Finset.univ.filter single, earned V D j w' i +
          rate V * lower j * (∑ i ∈ Finset.univ.filter binary, w' i),
        (1-upper j)*(∑ i ∈ Finset.univ.filter binary, w' i)] := by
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

end Shannon.Layer.Active.Chain
