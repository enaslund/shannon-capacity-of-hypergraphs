module

public import Shannon.TritHost

@[expose] public section

/-!
# Marked arms with a reserved trit

At the marked trit we can join the two doubled lifts before applying the
ordered rule. At later positions we can instead start from a ternary
quotient on a smaller set. Both operations give subsets of the same host.
-/

noncomputable section
namespace Shannon.Schedule.Trit
open Tensor (Global)
open Target (cap)
open Region Orders Base

variable {α : Type} {v : ℕ → ℝ} {B : Base α} {V : Global cap}
  {J : Finset ℕ} {e : Option ℕ} {i : Fin 3} {a b c : ℝ} {j : ℕ}

def pathAt (B : Base α) (j : ℕ) (x : Word α) := B.along (some 0) j (view x)

lemma path_reads : Reads ((product B).host v) (pathAt B j) :=
  fun _ _ _ h => last_projection _ _ (physical_of (project h))

lemma finished (p : Has V ((product B).host v)
    (fun x => inSet J x ∧ (pathAt B j x).1 = i) a) :
    Arm B v V J (some 0) i a :=
  p.weaken fun x h => ⟨h.1, (path_label (some 0) j (B.cell (view x))).symm.trans h.2⟩

lemma branch (h₀ : 0 ∉ J) (hi : i ≠ 0) (A : B.Arm v V J none i a) :
    Has V ((product B).host v) (Part (inSet J) (pathAt B 0) (advance i) 0) (2*a) := by
  apply twice A
  intro x hx t ht
  refine ⟨hx.1, ?_⟩
  rw [pathAt,on_double _ ht,enters h₀ hx,ite_eq_right hi]

lemma single (h₀ : 0 ∉ J) (A : B.Arm v V J none i a) :
    Has V ((product B).host v) (Part (inSet J) (pathAt B 0) i 2) a := by
  apply stamp 2 (unmarked h₀ A)
  intro x hx
  refine ⟨hx.1, ?_⟩
  rw [pathAt,on_single h₀ hx.1,stays h₀ hx]

lemma start (h₀ : 0 ∉ J) (A : B.Arm v V J none 2 a) (C : B.Arm v V J none 1 c) :
    Arm B v V J (some 0) 1 (Binary.S V (2*a) c) :=
  finished (join path_reads (branch h₀ (by decide) A) (last_only (single h₀ C)))

lemma start_sum (h₀ : 0 ∉ J) (A : B.Arm v V J none 1 a)
    (C : B.Arm v V J none 2 c) (Z : B.Arm v V J none 0 b) :
    Arm B v V J (some 0) 2 (Binary.S V (2*a) (2*b+c)) := by
  have add : Has V ((product B).host v) (Part (inSet J) (pathAt B 0) 2 1) (2*b) := by
    apply twice Z
    intro x hx t ht
    refine ⟨hx.1, ?_⟩
    rw [pathAt,on_double _ ht,enters h₀ hx]
    rfl
  exact finished (join path_reads (branch h₀ (by decide) A)
    (independent_sum path_reads add (single h₀ C)))

lemma center {z : α} (hz : B.role z = 0) (hw : 0 < B.w z) (J : Finset ℕ) (e : Option ℕ) :
    Arm B v V J e 0 (B.w z) := by
  apply point (x := ((z,2),∅)) _ hw
  · simp [host,product]
  · exact ⟨Finset.empty_subset _,(label_zero _ _).mpr (by simp [cell,view,hz,centre])⟩

lemma view_set {x : Word α} (hx : inSet J x) : inSet (insert 0 J) (view x) := by
  unfold inSet view
  split
  · exact (Finset.erase_subset ..).trans (Finset.Subset.trans hx (Finset.subset_insert ..))
  · exact Finset.insert_subset_insert _ hx

lemma put (h : j ≠ 0) (x : Word α) : view (setZero j x) = setZero j (view x) := by
  by_cases ht : x.1.2 = 2
  · simp [view,setZero,ht,Finset.erase_insert_of_ne h]
  · simp [view,setZero,ht,Finset.insert_comm]

/-- Set a fresh binary position to the doubled letter. Its price
multiplies the bound and its index belongs to the new mask. -/
lemma lift (hj : j ∉ J) (hv : 0 < v j) {p : Word α → Prop}
    (A : Arm B v V J e i a)
    (mem : ∀ x : Word α, inSet J x → B.atLabel (insert 0 J) e i (view x) →
      p (setZero j x)) : Has V ((product B).host v) p (v j*a) := by
  apply Has.scaled A hv (setZero j)
  · exact fun x hx => mem x hx.1 ⟨view_set hx.1,hx.2⟩
  · intro x y z hx hy hz he
    refine ⟨he.1,?_⟩
    have g := physical_drop j (physical_of he)
    rw [erase_zero hj hx.1,erase_zero hj hy.1,erase_zero hj hz.1] at g
    exact g.2
  · intro x hx
    have h : j ∉ x.2 := fun m => hj (hx.1 m)
    simp [host,setZero,Finset.prod_insert h,mul_assoc]

lemma next (hn : j ≠ 0) (hj : j ∉ J) (hv : 0 < v j)
    (A : Arm B v V J none 2 a) (C : Arm B v V J (some 0) 1 c) (Z : Arm B v V J none 0 b) :
    Arm B v V (insert j J) (some 0) 1 (Binary.S V (v j*a) (v j*b+c)) := by
  have hf : j ∉ insert 0 J := by simp [hj,hn]
  apply finished (j := j)
  apply join path_reads
  · apply lift hj hv A
    intro x hx ha
    refine ⟨Finset.insert_subset_insert _ hx, ?_⟩
    rw [pathAt,put hn,enters hf ha]
    rfl
  apply independent_sum path_reads
  · apply lift hj hv Z
    intro x hx ha
    refine ⟨Finset.insert_subset_insert _ hx, ?_⟩
    rw [pathAt,put hn,enters hf ha]
    simp [hn.symm]
  apply Has.weaken C
  intro x hx
  exact ⟨Finset.Subset.trans hx.1 (Finset.subset_insert ..),
    stays hf ⟨view_set hx.1,hx.2⟩⟩

def duo (B : Base α) (x : Word α) := B.duo 0 1 (view x)

lemma paired_reads : Reads ((product B).host v) (duo B) :=
  fun _ _ _ h => duo_reads _ _ _ (project h)

private lemma left (h₀ : 0 ∉ J) (A : B.Arm v V J (some 1) 0 a)
    (K : B.Arm v V J (some 1) 1 b) (L : B.Arm v V J none 2 c) :
    Has V ((product B).host v) (fun x => inSet J x ∧ (duo B x).1 = 1)
      (Binary.S V (2*b) (2*a+c)) := by
  have h : (0:ℕ) ≠ 1 := by decide
  apply join paired_reads
  · apply twice K
    intro x hx t ht
    refine ⟨hx.1,(paired_sets h _).2.1.mpr ⟨?_,?_⟩⟩
    · simp [digit_view,digit₀,tag,ht]
    · rw [on_double _ ht,erase_zero h₀ hx.1]
      exact hx.2
  apply independent_sum paired_reads
  · apply twice A
    intro x hx t ht
    refine ⟨hx.1,(paired_sets h _).2.2.1.mpr ⟨?_,?_⟩⟩
    · simp [digit_view,digit₀,tag,ht]
    · rw [on_double _ ht,erase_zero h₀ hx.1]
      exact hx.2
  apply stamp 2 L
  intro x hx
  refine ⟨hx.1,(paired_sets h _).2.2.2.1.mpr ⟨?_,?_⟩⟩
  · rw [digit_view]
    rfl
  · have hn : 0 ∉ x.2 := fun m => h₀ (hx.1 m)
    rw [on_single h₀ hx.1,show drop 0 (B.cell x) = B.cell x by simp [drop,cell,hn]]
    exact hx.2

private lemma right (h₁ : 1 ∉ J) (hv : 0 < v 1) (A : Arm B v V J (some 0) 0 a)
    (K : Arm B v V J (some 0) 1 b) (L : Arm B v V J (some 0) 2 c) :
    Has V ((product B).host v) (fun x => inSet (insert 1 J) x ∧ (duo B x).1 = 2)
      (Binary.S V (v 1*c) (v 1*a+b)) := by
  have h : (0:ℕ) ≠ 1 := by decide
  have hf : 1 ∉ insert 0 J := by simp [h₁]
  apply join paired_reads
  · apply lift h₁ hv L
    intro x hx ha
    refine ⟨Finset.insert_subset_insert _ hx,(paired_sets h _).2.2.2.2.1.mpr ⟨?_,?_⟩⟩
    · rw [put h.symm]
      simp [digit,cell,setZero]
    · rw [put h.symm,erase_zero hf ha.1]
      exact ha.2
  apply independent_sum paired_reads
  · apply lift h₁ hv A
    intro x hx ha
    refine ⟨Finset.insert_subset_insert _ hx,(paired_sets h _).2.2.2.2.2.1.mpr ⟨?_,?_⟩⟩
    · rw [put h.symm]
      simp [digit,cell,setZero]
    · rw [put h.symm,erase_zero hf ha.1]
      exact ha.2
  apply Has.weaken K
  intro x hx
  have hn : 1 ∉ (view x).2 := fun m => hf (view_set hx.1 m)
  refine ⟨Finset.Subset.trans hx.1 (Finset.subset_insert ..),
    (paired_sets h _).2.2.2.2.2.2.mpr ⟨?_,?_⟩⟩
  · simp [digit,cell,hn]
  · rw [show drop 1 (B.cell (view x)) = B.cell (view x) by simp [drop,cell,hn]]
    exact hx.2

/-- Both final arms belong to one cube of ordered positions with one
additional ternary factor. -/
theorem paired_price [Fintype α] [Nonempty α] (hv : ∀ j, 0 < v j) (hw : ∀ i, 0 < B.w i)
    (z : α) (hz : B.role z = 0) (h₀ : 0 ∉ J) (h₁ : 1 ∉ J) {b₁ c₁ b₂ c₂ : ℝ}
    (K : Arm B v V J (some 0) 1 b₁) (L : Arm B v V J (some 0) 2 c₁)
    (M : B.Arm v V (insert 1 J) (some 1) 1 b₂)
    (N : B.Arm v V (insert 1 J) none 2 c₂) :
    signedCost V (B.w z) (Binary.S V (2*b₂) (2*B.w z+c₂))
      (Binary.S V (v 1*c₁) (v 1*B.w z+b₁)) ≤
      (capacity C3 * ∏ j ∈ insert 1 J, Binary.s V (v j)) * B.M.price V B.w := by
  have l := left (by simp [h₀]) (Base.center z (hw z) hz _ _) M N
  have r := right h₁ (hv 1) (center hz (hw z) _ _) K L
  rw [mul_comm (capacity C3),mul_assoc,mul_comm (capacity C3)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (product_price V hw)
    (Finset.prod_nonneg fun j _ => (V.pos (Binary.sun (v j))).le))
  refine close hv (fun i => hw i.1) (fun x => (duo B x).1)
    (fun _ _ _ h => (paired_reads _ _ _ h).1) ?_ l r
  apply point (x := ((z,2),∅)) _ (hw z)
  · simp [host,product]
  · refine ⟨Finset.empty_subset _,congrArg Prod.fst
      ((paired_sets (by decide : (0:ℕ) ≠ 1) _).1.mpr ?_)⟩
    simp [firstRole,ordinary,drop,cell,view,hz,digit]

end Shannon.Schedule.Trit
