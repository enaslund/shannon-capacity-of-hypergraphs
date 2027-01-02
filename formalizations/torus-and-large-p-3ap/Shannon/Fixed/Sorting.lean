module

public import Shannon.Fixed.Variation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

/-! # Sorting the weights

For a threshold at rank i in the decreasing rearrangement, only i
positions can exceed the threshold. For three ranks summing to at most
m−1, a triple summing to m−1 avoids all three exceptional sets.
-/

namespace Shannon.Dyad
open Finset Real
noncomputable section

variable {m : ℕ}

lemma avoid (σ : Equiv.Perm (Fin m)) (i j k : Fin m) (h : i.val+j.val+k.val ≤ m-1) :
    ∃ e : Triple m, i ≤ σ.symm e.a ∧ j ≤ σ.symm e.b ∧ k ≤ σ.symm e.c := by
  let B (i : Fin m) := (Iio i).image fun u => (σ u).val
  have hc (i) : (B i).card ≤ i.val := card_image_le.trans_eq (Fin.card_Iio i)
  have hh (i u : Fin m) (hu : u.val ∉ B i) : i ≤ σ.symm u := by
    by_contra! ht
    exact hu (mem_image.mpr ⟨σ.symm u,mem_Iio.mpr ht,by simp⟩)
  obtain ⟨c,hc₁,hc₂⟩ := exists_mem_notMem_of_card_lt_card
    (show (B k).card < (range (k.val+1)).card by rw [card_range]; exact Nat.lt_succ_of_le (hc k))
  rw [mem_range] at hc₁
  let d := m-1-c
  have hd : i.val+j.val ≤ d := by unfold d; omega
  let C := (B j).image (d - ·)
  have hs : (B i ∪ C).card ≤ d :=
    (card_union_le _ _).trans ((Nat.add_le_add (hc i) (card_image_le.trans (hc j))).trans hd)
  obtain ⟨a,ha,hb⟩ := exists_mem_notMem_of_card_lt_card
    (show (B i ∪ C).card < (range (d+1)).card by rw [card_range]; exact Nat.lt_succ_of_le hs)
  rw [mem_range] at ha
  rw [mem_union,not_or] at hb
  have hl : d < m := by unfold d; omega
  refine ⟨⟨⟨a,by omega⟩,⟨d-a,by omega⟩,⟨c,by omega⟩,by dsimp; unfold d at *; omega⟩,
    hh i _ hb.1,hh j _ ?_,hh k _ hc₂⟩
  exact fun e => hb.2 (mem_image.mpr ⟨d-a,e,by omega⟩)

namespace Peak
variable (P : Peak m)

lemma strict {v : Fin m → ℝ} (hv : ∀ i, 0 < v i) (ht : ∑ i, v i = 1)
    {K : ℝ} (hk : 0 < K)
    (h : ∀ e : Triple m, 1 ≤ K*v e.a * (K*v e.b) * (K*v e.c))
    (hne : P.p ≠ v) : P.K < K := by
  have hm : 0 ≤ ∑ i, P.p i * log (K*v i) := by
    rw [p,average]
    apply sum_nonneg
    intro e _
    have ha := hv e.a
    have hb := hv e.b
    have hc := hv e.c
    have hx := log_nonneg (h e)
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hx
    exact mul_nonneg (P.prob.1 _) (div_nonneg hx (by norm_num))
  have hu : ∑ i, (P.p i * log (v i) - P.p i * log (P.p i)) < ∑ i, (v i - P.p i) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact sum_lt_sum (fun i _ => log_term (P.nonneg _) (hv i).le (fun _ => hv i))
      ⟨i,mem_univ _,log_strict (P.pos i) (hv i) hi⟩
  rw [sum_sub_distrib,sum_sub_distrib,ht,P.total,P.sum_log] at hu
  simp only [log_mul hk.ne' (hv _).ne',mul_add,sum_add_distrib,← sum_mul,P.total,one_mul] at hm
  exact (exp_lt_exp.mpr (show P.H < log K by linarith)).trans_eq (exp_log hk)

lemma down (i j k : Fin m) (h : i.val+j.val+k.val ≤ m-1) :
    1 ≤ P.W i * P.W j * P.W k := by
  let σ := Tuple.sort fun l => -P.p l
  have hs {a b} (e : a ≤ σ.symm b) : P.p b ≤ P.p (σ a) := by
    have f := Tuple.monotone_sort (fun l => -P.p l) e
    simpa [Function.comp_apply,σ] using f
  have hw (a b c : Fin m) (hu : a.val+b.val+c.val ≤ m-1) :
      1 ≤ P.W (σ a) * P.W (σ b) * P.W (σ c) := by
    obtain ⟨e,ha,hb,hc⟩ := avoid σ a b c hu
    apply (P.weight e).trans
    have le {i j} (h : i ≤ σ.symm j) : P.W j ≤ P.W (σ i) :=
      mul_le_mul_of_nonneg_left (hs h) P.positive.le
    have wp (i) : 0 ≤ P.W i := mul_nonneg P.positive.le (P.nonneg _)
    exact mul_le_mul (mul_le_mul (le ha) (le hb) (wp _) (wp _)) (le hc) (wp _)
      (mul_nonneg (wp _) (wp _))
  have he : P.p = P.p ∘ σ := by
    by_contra hn
    exact lt_irrefl P.K (P.strict (fun _ => P.pos _)
      ((Equiv.sum_comp σ P.p).trans P.total) P.positive
      (fun e => hw e.a e.b e.c e.total.le) hn)
  have f (a) : P.W (σ a) = P.W a := congrArg (P.K * ·) (congrFun he a).symm
  simpa only [f] using hw i j k h

end Peak
end
end Shannon.Dyad
