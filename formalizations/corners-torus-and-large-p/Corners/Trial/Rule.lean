module

public import Corners.Trial.Mesh
public import Corners.Mix

/-! # Normalized weights on lifts and the adjacent-pair construction -/

@[expose] public section
noncomputable section
namespace Corners.Trial
open MeasureTheory Set Real Coding

/-- A phase on the next axis can redistribute mass in each coset of Pℤ. -/
structure Rule (P : ℝ) (f : ℝ → ℝ) (r : ℝ → ℝ → ℝ) : Prop where
  nn : ∀ t a, 0 ≤ r t a
  periodic : ∀ t a (k : ℤ), r t (a+k) = r t a
  bound : ∀ t ∈ Ico 0 P, ∀ a, ∀ s : Finset ℤ,
    ∑ k ∈ s, f (t+P*k) * r (t+P*k) a ≤ ∑' k : ℤ, f (t+P*k)

variable {P : ℝ} {f : ℝ → ℝ} {r : ℝ → ℝ → ℝ}

lemma Bell.series (hf : Bell f) (hP : 0 < P) (t : ℝ) :
    Summable (fun k : ℤ => f (t+P*k)) := by
  refine summable_of_sum_le (fun _ => (hf.pos _).le) fun _ => separated hf hP ?_
  intro i _ j _ hij
  rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hP]
  apply le_mul_of_one_le_right hP.le
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij)

lemma of_pairs (hP : 0 < P) (hf : Bell f)
    (hn : ∀ t a, 0 ≤ r t a) (hper : ∀ t a (k : ℤ), r t (a+k) = r t a)
    (pair : ∀ t ∈ Ioo 0 P, ∀ a, f t * r t a + f (t-P) * r (t-P) a = f t + f (t-P))
    (rest : ∀ t, t ∉ Ioo 0 P → t ∉ Ioo (-P) 0 → ∀ a, r t a = 1) : Rule P f r := by
  refine ⟨hn,hper,?_⟩
  intro t ht a s
  let U : Finset ℤ := {0,-1}
  let V := s ∪ U
  have hU : U ⊆ V := Finset.subset_union_right
  apply (Finset.sum_le_sum_of_subset_of_nonneg (show s ⊆ V from Finset.subset_union_left)
    (fun _ _ _ => mul_nonneg (hf.pos _).le (hn _ _))).trans
  apply le_trans _ ((hf.series hP t).sum_le_tsum V fun _ _ => (hf.pos _).le)
  rw [← Finset.sum_sdiff hU,← Finset.sum_sdiff (f := fun k : ℤ => f (t+P*k)) hU]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro k hk
    have he : k ≠ 0 ∧ k ≠ -1 := by simpa [U] using (Finset.mem_sdiff.mp hk).2
    have h : t+P*k ≤ -P ∨ P ≤ t+P*k := by
      rcases (show k ≤ -2 ∨ 1 ≤ k by omega) with h|h
      · left
        have h' : (k : ℝ) ≤ -2 := by exact_mod_cast h
        nlinarith [ht.2]
      · right
        have h' : (1:ℝ) ≤ k := by exact_mod_cast h
        nlinarith [ht.1]
    rw [rest _ (fun e => by rcases h with h|h <;> linarith [e.1,e.2])
      (fun e => by rcases h with h|h <;> linarith [e.1,e.2]),mul_one]
  · simp only [U,Finset.sum_pair (by decide : (0:ℤ) ≠ -1),Int.cast_zero,Int.cast_neg,
      Int.cast_one,mul_zero,add_zero,mul_neg_one,← sub_eq_add_neg]
    rcases ht.1.eq_or_lt with e|h
    · subst t
      rw [zero_sub,rest 0 (by simp) (by simp),rest (-P) (by simp [hP.le]) (by simp)]
      simp
    · exact (pair t ⟨h,ht.2⟩ a).le

end Corners.Trial
