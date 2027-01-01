module

public import CompleteGraph.Rank

@[expose] public section

/-!
# A priced basis for a nonuniform alphabet

At letter i retain its point indicator at price pᵢ, except that a
rank increase with pᵢ < 1 replaces this indicator by a price-one
pivot. Forward elimination recovers every direction at price one.
Back substitution recovers each active indicator at its own price.
-/

noncomputable section
namespace Shannon.Complete.Trial.Rank
open ListPrice Finset
open scoped Classical

variable {n : ℕ}

structure Prices (n : ℕ) where
  value : Fin n → ℝ
  nn : ∀ i, 0 ≤ value i
  mono : Monotone value

private theorem recover {f : Fin n → E} {U : Submodule E (Fin n → E)}
    (h : ∀ i, f i ≠ 0 → point E i ∈ U) : f ∈ U := by
  have he : f = ∑ i, f i • point E i := by
    funext j
    simp [Finset.sum_apply,point]
  rw [he]
  refine U.sum_mem fun i _ => ?_
  by_cases hn : f i = 0
  · rw [hn,zero_smul]; exact U.zero_mem
  exact U.smul_mem _ (h i hn)

variable (p : Prices n) (b : Bool) (u : Fin n → Color)

def keep (i : Fin n) := p.value i < 1 ∧ Hit b u i

def list : ListPrice E (Fin n) where
  Index := Fin n
  vec i := if keep p b u i then pivot b u i else point E i
  price i := (if u i ≠ 0 then (1:ℝ) else 0) * p.value i +
    flag b u i * max (1-p.value i) 0
  nonneg i := add_nonneg (mul_nonneg (by split <;> norm_num) (p.nn i))
    (mul_nonneg (flag_nonneg _ _ _) (le_max_right _ _))

lemma keep_mem {i : Fin n} (h : keep p b u i) :
    pivot b u i ∈ (list p b u).space 1 := by
  have h' : 1 ≤ (list p b u).price i := by
    simp only [list,flag,ite_eq_left (hit_active b u h.2),ite_eq_left h.2,
      max_eq_left (sub_nonneg.mpr h.1.le)]
    linarith
  simpa only [list,ite_eq_left h] using (list p b u).mem h'

lemma skip_mem {i : Fin n} (h : ¬ keep p b u i) (a : u i ≠ 0) :
    point E i ∈ (list p b u).space (p.value i) := by
  have h' : p.value i ≤ (list p b u).price i := by
    simp only [list,ite_eq_left a,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (flag_nonneg _ _ _) (le_max_right _ _))
  simpa only [list,ite_eq_right h] using (list p b u).mem h'

lemma indicator_mem (i : Fin n) (a : u i ≠ 0) :
    point E i ∈ (list p b u).space (p.value i) := by
  induction i using (wellFounded_gt (α := Fin n)).induction with
  | h i ih =>
    by_cases h : keep p b u i
    · have spec := pivot_spec b u h.2
      let L := list p b u
      let U := L.space (p.value i)
      have hf : pivot b u i ∈ U := L.antitone h.1.le (keep_mem p b u h)
      have hr : pivot b u i - point E i ∈ U := by
        apply recover
        intro j hj
        have ne : j ≠ i := by
          intro eq
          subst j
          simp [point,spec.2.1] at hj
        have k : i < j := lt_of_not_ge fun le => by
          simp [point,ne,spec.2.2 j (lt_of_le_of_ne le ne)] at hj
        have aj : u j ≠ 0 := fun hz => by
          simp [point,ne,supported b u spec.1 j hz] at hj
        exact L.antitone (p.mono k.le) (ih j k aj)
      simpa only [sub_sub_cancel] using U.sub_mem hf hr
    · exact skip_mem p b u h a

private theorem clear_prefix {f : Fin n → E} (hf : f ∈ highSpace b u) (m : ℕ) :
    ∃ g ∈ highSpace b u, f-g ∈ (list p b u).space 1 ∧
      ∀ j : Fin n, j.val < m → p.value j < 1 → g j = 0 := by
  let U := (list p b u).space 1
  induction m with
  | zero => exact ⟨f,hf,by rw [sub_self]; exact U.zero_mem,by simp⟩
  | succ m ih =>
    obtain ⟨g,hg,sub,prior⟩ := ih
    by_cases h : ∃ i : Fin n, i.val = m ∧ p.value i < 1 ∧ g i ≠ 0
    · obtain ⟨i,rfl,lo,ne⟩ := h
      have zero (j : Fin n) (hj : j < i) := prior j hj ((p.mono hj.le).trans_lt lo)
      have hi := hit_of_nonzero b u hg ne zero
      obtain ⟨mem,one,early⟩ := pivot_spec b u hi
      refine ⟨g - g i • pivot b u i,(highSpace _ _).sub_mem hg
        ((highSpace _ _).smul_mem _ mem),?_,?_⟩
      · rw [sub_sub_eq_add_sub,add_sub_right_comm]
        exact U.add_mem sub (U.smul_mem _ (keep_mem p b u ⟨lo,hi⟩))
      · intro j hj _
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|hj
        · simp [zero j hj,early j hj]
        · rw [Fin.ext hj]; simp [one]
    · refine ⟨g,hg,sub,fun j hj lj => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with k|k
      · exact prior _ k lj
      exact not_ne_iff.mp (fun ne => h ⟨j,k,lj,ne⟩)

lemma high_mem {f : Fin n → E} (hf : f ∈ highSpace b u) :
    f ∈ (list p b u).space 1 := by
  obtain ⟨g,hg,sub,prior⟩ := clear_prefix p b u hf n
  have h : g ∈ (list p b u).space 1 := by
    apply recover
    intro i hi
    have hp : 1 ≤ p.value i := le_of_not_gt (fun h => hi (prior i i.isLt h))
    have hi' : u i ≠ 0 := fun h => hi (supported b u hg i h)
    exact (list p b u).antitone hp (indicator_mem p b u i hi')
  simpa only [sub_add_cancel] using ((list p b u).space 1).add_mem sub h

def question : ColumnList b u :=
  ⟨list p b u,p.value,p.nn,fun v => high_mem p b u (direction b u v),indicator_mem p b u⟩

end Shannon.Complete.Trial.Rank
