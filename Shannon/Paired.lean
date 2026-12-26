module

public import Shannon.Cube

@[expose] public section

/-!
# Two final coordinates with a common prefix
The estimates for the positive blocks use three schedules. They all refer
to the same product. Each new position is paid for once.
-/
noncomputable section
namespace Shannon.Schedule.Base
open Tensor (Global Graph)
open Region Orders
variable {α : Type} {T : Graph} {V : Global T} {B : Base α}
    {a b c : ℝ} {v : ℕ → ℝ} {J : Finset ℕ} {e r : ℕ}

lemma empty_role (i : α) (hi : 0 < B.w i) (J : Finset ℕ) (e : Option ℕ) :
    B.Arm v V J e (B.role i) (B.w i) := by
  apply point (x := (i,∅)) _ hi
  · simp [host]
  · refine ⟨Finset.empty_subset _, ?_⟩
    cases e <;> simp [label,moved,ordinary,cell]

lemma center (i : α) (hi : 0 < B.w i) (h0 : B.role i = 0)
    (J : Finset ℕ) (e : Option ℕ) : B.Arm v V J e 0 (B.w i) :=
  h0 ▸ empty_role i hi J e

def duo (B : Base α) (e r : ℕ) (x : Raw α) := pairedPath e r (B.cell x)

lemma duo_reads : Reads (B.host v) (B.duo e r) :=
  fun _ _ _ h => paired_projection e r (physical_of h)

private lemma ones {j : ℕ} {x : Raw α} (hj : j ∉ J) (hx : inSet J x) :
    digit j (B.cell x) = 1 ∧ drop j (B.cell x) = B.cell x := by
  have hn : j ∉ x.2 := fun m => hj (hx m)
  simp [digit,cell,hn,drop]

lemma duoLeft (hne : e ≠ r) (he : e ∉ J) (hv : 0 < v e)
    (A : B.Arm v V J (some r) 0 a)
    (K : B.Arm v V J (some r) 1 b) (L : B.Arm v V J none 2 c) :
    Has V (B.host v) (fun x => inSet (insert e J) x ∧ (B.duo e r x).1 = 1)
      (Binary.S V (v e*b) (v e*a+c)) := by
  apply join duo_reads
  · apply lift_zero he hv K
    intro x hx
    refine ⟨Finset.insert_subset_insert _ hx.1,(paired_sets hne _).2.1.mpr ⟨?_,?_⟩⟩
    · simp [digit,cell,setZero]
    · rw [erase_zero he hx.1]
      exact hx.2
  apply independent_sum duo_reads
  · apply lift_zero he hv A
    intro x hx
    refine ⟨Finset.insert_subset_insert _ hx.1,(paired_sets hne _).2.2.1.mpr ⟨?_,?_⟩⟩
    · simp [digit,cell,setZero]
    · rw [erase_zero he hx.1]
      exact hx.2
  apply Has.weaken L
  intro x hx
  obtain ⟨h,d⟩ := ones (B := B) he hx.1
  refine ⟨Finset.Subset.trans hx.1 (Finset.subset_insert _ _),
    (paired_sets hne _).2.2.2.1.mpr ⟨h,?_⟩⟩
  rw [d]
  exact hx.2

lemma duoRight (hne : e ≠ r) (hr : r ∉ J) (hv : 0 < v r)
    (A : B.Arm v V J (some e) 0 a)
    (K : B.Arm v V J (some e) 1 b) (L : B.Arm v V J (some e) 2 c) :
    Has V (B.host v) (fun x => inSet (insert r J) x ∧ (B.duo e r x).1 = 2)
      (Binary.S V (v r*c) (v r*a+b)) := by
  apply join duo_reads
  · apply lift_zero hr hv L
    intro x hx
    refine ⟨Finset.insert_subset_insert _ hx.1,(paired_sets hne _).2.2.2.2.1.mpr ⟨?_,?_⟩⟩
    · simp [digit,cell,setZero]
    · rw [erase_zero hr hx.1]
      exact hx.2
  apply independent_sum duo_reads
  · apply lift_zero hr hv A
    intro x hx
    refine ⟨Finset.insert_subset_insert _ hx.1,(paired_sets hne _).2.2.2.2.2.1.mpr ⟨?_,?_⟩⟩
    · simp [digit,cell,setZero]
    · rw [erase_zero hr hx.1]
      exact hx.2
  apply Has.weaken K
  intro x hx
  obtain ⟨h,d⟩ := ones (B := B) hr hx.1
  refine ⟨Finset.Subset.trans hx.1 (Finset.subset_insert _ _),
    (paired_sets hne _).2.2.2.2.2.2.mpr ⟨h,?_⟩⟩
  rw [d]
  exact hx.2

theorem paired_price [Fintype α] [Nonempty α] (hv : ∀ j, 0 < v j) (hw : ∀ i, 0 < B.w i)
    (i : α) (hi : B.role i = 0) (hne : e ≠ r) (he : e ∉ J) (hr : r ∉ J)
    {b₁ c₁ b₂ c₂ : ℝ}
    (K : B.Arm v V (insert e J) (some e) 1 b₁)
    (L : B.Arm v V (insert e J) (some e) 2 c₁)
    (M : B.Arm v V (insert r J) (some r) 1 b₂)
    (N : B.Arm v V (insert r J) none 2 c₂) :
    signedCost V (B.w i) (Binary.S V (v e*b₂) (v e*B.w i+c₂))
      (Binary.S V (v r*c₁) (v r*B.w i+b₁)) ≤
      (∏ j ∈ insert e (insert r J), Binary.s V (v j)) * B.M.price V B.w := by
  have l := duoLeft hne (by simp [hne,he]) (hv e) (center i (hw i) hi _ _) M N
  have k := duoRight hne (by simp [hne.symm,hr]) (hv r) (center i (hw i) hi _ _) K L
  rw [Finset.insert_comm] at k
  refine close hv hw (fun x => (B.duo e r x).1) (fun _ _ _ h => (paired_projection e r (physical_of h)).1) ?_ l k
  apply point (x := (i,∅)) _ (hw i)
  · simp [host]
  · refine ⟨Finset.empty_subset _, congrArg Prod.fst ((paired_sets hne _).1.mpr ?_)⟩
    simp [firstRole,ordinary,drop,cell,hi,digit]

end Shannon.Schedule.Base
