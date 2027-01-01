module

public import CompleteGraph.RankBound

@[expose] public section

/-!
# Explicit cube-root bound with vertex weights

Only three rank increments are needed for the decimal coefficients.
Choosing the price from the discounted sum automatically keeps these
three indicators below one, even if a later indicator is very expensive.
-/

noncomputable section
namespace Shannon.Complete
open Finset
namespace Trial.Discount
open Table Rank

variable {n : ℕ}

private theorem prefix_le {m : ℕ} (h : m ≤ n) (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ j : Fin m, f (j.castLE h) ≤ ∑ i, f i := by
  rw [← sum_image (Fin.castLE_injective h).injOn]
  exact sum_le_univ_sum_of_nonneg hf

lemma cost_drop (hn : 3 ≤ n) (p : Prices n) (hp : p.value (ix hn 2) ≤ 1) :
    expense p + (p.value (ix hn 0) + 0.808176*p.value (ix hn 1) +
      0.409142*p.value (ix hn 2)) ≤ (∑ i, p.value i) + D/T := by
  let g (i : Fin n) := c i * min (p.value i) 1
  have aux : (∑ j : Fin 3, ((millionths j:ℝ)/10^6) * p.value (ix hn j)) ≤ ∑ i, g i := by
    refine le_trans ?_ (prefix_le hn g fun i =>
      mul_nonneg (c_nn i) (le_min (p.nn i) zero_le_one))
    refine sum_le_sum fun j _ => ?_
    have e : ix hn j ≤ ix hn 2 := show j.val ≤ 2 by omega
    change _ ≤ c (ix hn j) * min (p.value (ix hn j)) 1
    rw [min_eq_left ((p.mono e).trans hp)]
    exact mul_le_mul_of_nonneg_right (first_three hn j) (p.nn _)
  have eq : (∑ i, c i * max (1-p.value i) 0) + (∑ i, g i) = ∑ i : Fin n, c i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold g
    rw [← mul_add]
    rcases le_total (p.value i) 1 with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h),sub_add_cancel,mul_one]
    · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),zero_add,mul_one]
  rw [Fin.sum_univ_three] at aux
  norm_num [millionths] at aux
  unfold expense
  linarith only [aux,eq,sum_bound n]

def corrected (hn : 3 ≤ n) (w : Fin n → ℝ) :=
  (∑ i, w i ^ 3) - w (ix hn 0)^3 - 0.808176*w (ix hn 1)^3 - 0.409142*w (ix hn 2)^3

theorem corrected_pos (hn : 4 ≤ n) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : Monotone w) (h : ∃ i, 0 < w i) :
    0 < corrected (by omega) w ∧
      z * w (ix (by omega) 2)^3 ≤ corrected (by omega) w := by
  have h3 : 3 ≤ n := by omega
  have u := prefix_le hn (fun i => w i ^ 3) (fun i => pow_nonneg (hw i) _)
  rw [Fin.sum_univ_four] at u
  change w (ix h3 0)^3 + w (ix h3 1)^3 + w (ix h3 2)^3 +
    w ((3 : Fin 4).castLE hn)^3 ≤ _ at u
  have m (i j : Fin n) (a : i ≤ j) : w i ^ 3 ≤ w j ^ 3 :=
    pow_le_pow_left₀ (hw _) (hs a) _
  have e := m (ix h3 2) ((3 : Fin 4).castLE hn) (show (2:ℕ) ≤ 3 by decide)
  have f := m (ix h3 0) (ix h3 1) (show (0:ℕ) ≤ 1 by decide)
  have g := m (ix h3 1) (ix h3 2) (show (1:ℕ) ≤ 2 by decide)
  have a := pow_nonneg (hw (ix h3 0)) 3
  have b : 0 < ∑ i, w i ^ 3 :=
    sum_pos' (fun i _ => pow_nonneg (hw i) _) ⟨h.choose,mem_univ _,pow_pos h.choose_spec _⟩
  unfold corrected z
  constructor <;> linarith only [u,e,f,g,a,b]

theorem discounted (hn : 4 ≤ n) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : Monotone w) (h : ∃ i, 0 < w i) :
    kWeighted w ^ 3 ≤ slope * corrected (by omega) w := by
  have h3 : 3 ≤ n := by omega
  let r := corrected h3 w
  obtain ⟨hr,hh⟩ := corrected_pos hn w hw hs h
  let p := scaled w hw hs (z/r) (div_pos z_pos hr)
  have k : p.value (ix h3 2) ≤ 1 := by
    change z/r * _ ≤ _
    rw [div_mul_eq_mul_div,div_le_one hr]
    exact hh
  apply at_scale w hw hs h hr
  have e : (∑ i, p.value i) - (p.value (ix h3 0) + 0.808176*p.value (ix h3 1) +
      0.409142*p.value (ix h3 2)) = z := by
    simp only [p,scaled,← mul_sum]
    have m : z/r * corrected h3 w = z := div_mul_cancel₀ _ hr.ne'
    unfold corrected at m
    linarith only [m]
  change expense p ≤ _
  linarith only [cost_drop h3 p k,e]

end Trial.Discount

open Trial.Discount

/-- All finite alphabets with nonzero, nonnegative, increasingly ordered weights.
The three lightest weights receive explicit discounts. -/
theorem cube_root_weighted {n : ℕ} (hn : 4 ≤ n) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : Monotone w) (h : ∃ i, 0 < w i) :
    kWeighted w ^ 3 < 42.10676814 * ((∑ i, w i ^ 3) - w ⟨0,by omega⟩^3
      - 0.808176*w ⟨1,by omega⟩^3 - 0.409142*w ⟨2,by omega⟩^3) :=
  (discounted hn w hw hs h).trans_lt (mul_lt_mul_of_pos_right
    (by norm_num [Trial.Table.slope]) (corrected_pos hn w hw hs h).1)

end Shannon.Complete
