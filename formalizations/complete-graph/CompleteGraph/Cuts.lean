module

public import CompleteGraph.RankBound

@[expose] public section

/-!
# The full maximum over cuts

At a candidate scale the letters of price less than one form a prefix.
The arithmetic test for each of the n+1 possible prefixes gives a
single explicit maximum. The rank increments use finite sums over the
ordinary column draws, with the same probabilities as the finite bound.
-/

noncomputable section
namespace Shannon.Complete.Trial.Discount
open Finset Rank Table

variable {n : ℕ}

def initialSegment (m : Fin (n+1)) : Finset (Fin n) := univ.filter fun i => i.val < m.val

def B (m : Fin (n+1)) := D/T - ∑ i ∈ initialSegment m, c i

def cut (w : Fin n → ℝ) (m : Fin (n+1)) :=
  ((∑ i, w i^3) - ∑ i ∈ initialSegment m, c i * w i^3) / (1+B m/z)

def maximum (w : Fin n → ℝ) := univ.sup' univ_nonempty (cut w)

theorem B_nn (m : Fin (n+1)) : 0 ≤ B m :=
  sub_nonneg.mpr ((sum_le_univ_sum_of_nonneg c_nn).trans (sum_bound n))

theorem denominator (m : Fin (n+1)) : 0 < 1+B m/z :=
  add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (B_nn m) z_pos.le)

theorem positive (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ∃ i, 0 < w i) : 0 < maximum w := by
  have he : initialSegment (0 : Fin (n+1)) = ∅ := by ext; simp [initialSegment]
  have p : 0 < ∑ i, w i^3 :=
    sum_pos' (fun i _ => pow_nonneg (hw i) _) ⟨h.choose,mem_univ _,pow_pos h.choose_spec _⟩
  refine lt_of_lt_of_le ?_ (le_sup' (cut w) (mem_univ 0))
  rw [cut,he,sum_empty,sub_zero]
  exact div_pos p (denominator _)

lemma select (p : Prices n) :
    ∃ m : Fin (n+1), ∀ i : Fin n, p.value i < 1 ↔ i ∈ initialSegment m := by
  let s := univ.filter fun i => 1 ≤ p.value i
  by_cases h : s.Nonempty
  · let m := s.min' h
    have e : 1 ≤ p.value m := (mem_filter.mp (s.min'_mem h)).2
    refine ⟨m.castSucc,fun i => ?_⟩
    simp only [initialSegment,mem_filter,mem_univ,true_and,Fin.val_castSucc]
    change _ ↔ i < m
    exact ⟨fun k => lt_of_not_ge fun u => k.not_ge (e.trans (p.mono u)),
      fun k => lt_of_not_ge fun u => k.not_ge (s.min'_le _ (mem_filter.mpr ⟨mem_univ _,u⟩))⟩
  · refine ⟨Fin.last n,fun i => ?_⟩
    exact iff_of_true (lt_of_not_ge fun k => h ⟨i,mem_filter.mpr ⟨mem_univ _,k⟩⟩)
      (mem_filter.mpr ⟨mem_univ _,i.isLt⟩)

theorem remainder_eq (p : Prices n) (m : Fin (n+1))
    (h : ∀ i : Fin n, p.value i < 1 ↔ i ∈ initialSegment m) :
    expense p = (∑ i, p.value i) + (∑ i ∈ initialSegment m, c i) -
      ∑ i ∈ initialSegment m, c i * p.value i := by
  have he (i : Fin n) : c i * max (1-p.value i) 0 =
      if i ∈ initialSegment m then c i - c i*p.value i else 0 := by
    by_cases e : p.value i < 1
    · rw [max_eq_left (sub_nonneg.mpr e.le),ite_eq_left ((h i).mp e)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt e)),ite_eq_right (mt (h i).mpr e),mul_zero]
  rw [expense]
  simp_rw [he]
  rw [← sum_filter,show univ.filter (fun i => i ∈ initialSegment m) = initialSegment m by ext; simp,
    sum_sub_distrib,add_sub_assoc]

theorem meets_budget (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : Monotone w)
    {r : ℝ} (hr : 0 < r) (h : ∀ m, cut w m ≤ r) :
    expense (scaled w hw hs (z/r) (div_pos z_pos hr)) ≤ D/T + z := by
  let p := scaled w hw hs (z/r) (div_pos z_pos hr)
  obtain ⟨m,hm⟩ := select p
  have hz := z_pos
  have e : z/r * ((∑ i, w i^3) - ∑ i ∈ initialSegment m, c i*w i^3) ≤ z + B m := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hr]
    refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ (denominator m)).mp (h m)) hz.le).trans_eq ?_
    field_simp
  rw [remainder_eq p m hm]
  have f : ∑ i ∈ initialSegment m, c i*p.value i = (z/r)*(∑ i ∈ initialSegment m, c i*w i^3) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [f]
  simp only [p,scaled,← mul_sum]
  unfold B at e
  linarith only [e]

end Shannon.Complete.Trial.Discount

namespace Shannon.Complete
open Trial.Discount

/-- The rank-corrected maximum over all cuts, including the zero vector. -/
theorem cube_root_cuts {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : Monotone w) :
    kWeighted w ^ 3 ≤ 42.106768139 * maximum w := by
  by_cases h : ∃ i, 0 < w i
  · have hr := positive w hw h
    exact at_scale w hw hs h hr (meets_budget w hw hs hr fun m =>
      Finset.le_sup' (cut w) (Finset.mem_univ m))
  · have e (i : Fin n) : w i = 0 := le_antisymm (not_lt.mp (fun hi => h ⟨i,hi⟩)) (hw i)
    rw [weighted_zero h]
    have hu : 0 ≤ maximum w :=
      le_trans (show 0 ≤ cut w 0 by simp [cut,e])
        (Finset.le_sup' (cut w) (Finset.mem_univ 0))
    simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 42.106768139) hu

end Shannon.Complete
