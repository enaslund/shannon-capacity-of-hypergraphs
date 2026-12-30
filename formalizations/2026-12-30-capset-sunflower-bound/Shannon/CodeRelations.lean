module

public import Shannon.Products

@[expose] public section

/-!
# The three ordinary code conditions

Triples with a repeated index account for injectivity or the antichain
condition. Triples with distinct indices give the other obstruction.
-/

namespace Shannon
variable {ι α : Type} {n : ℕ}

private lemma tests (H : Weak α) (w : ι → Fin n → α) (R : ι → ι → Prop)
    (rotate : ∀ a b c, H a b c → H b c a)
    (pair : ∀ i j, (∀ t, H (w i t) (w i t) (w j t)) ↔ R i j) :
    IsCode H w ↔ (∀ i j, R i j → i = j) ∧
      ∀ i j k, i ≠ j → j ≠ k → k ≠ i → ¬∀ t, H (w i t) (w j t) (w k t) := by
  constructor
  · intro h
    exact ⟨fun i j hij => (h i i j ((pair i j).mpr hij)).2,
      fun i j k hij _ _ e => hij (h i j k e).1⟩
  rintro ⟨h,g⟩ i j k e
  by_cases hij : i=j
  · subst j
    exact ⟨rfl,h i k ((pair i k).mp e)⟩
  by_cases hjk : j=k
  · subst k
    exact ⟨(h j i ((pair j i).mp fun t => rotate _ _ _ (e t))).symm,rfl⟩
  by_cases hki : k=i
  · subst k
    exact (hij (h i j ((pair i j).mp fun t => rotate _ _ _ (rotate _ _ _ (e t))))).elim
  exact (g i j k hij hjk hki e).elim

theorem capset_iff (w : ι → Fin n → Fin 3) :
    IsCode C3 w ↔ Function.Injective w ∧
      ∀ i j k, i ≠ j → j ≠ k → k ≠ i → w i + w j + w k ≠ 0 := by
  rw [tests C3 w (fun i j => w i = w j) (by unfold C3; decide) (by
    intro i j
    rw [funext_iff]
    exact forall_congr' fun t =>
      (show ∀ a b, C3 a a b ↔ a=b by unfold C3; decide) _ _)]
  exact and_congr ⟨fun h _ _ => h _ _,fun h _ _ e => h e⟩
    (by simp only [Ne,funext_iff]; rfl)

/-- The set encoded by a binary indicator word. -/
def ones (x : Fin n → Fin 2) := {t | x t = 1}

theorem sunflower_iff (w : ι → Fin n → Fin 2) :
    IsCode S2 w ↔ (∀ i j, ones (w i) ⊆ ones (w j) → i = j) ∧
      ∀ i j k, i ≠ j → j ≠ k → k ≠ i →
      ¬(ones (w i) ∩ ones (w j) = ones (w j) ∩ ones (w k) ∧
        ones (w j) ∩ ones (w k) = ones (w k) ∩ ones (w i)) := by
  have pair (i j) : (∀ t, S2 (w i t) (w i t) (w j t)) ↔ ones (w i) ⊆ ones (w j) := by
    rw [Set.subset_def]
    exact forall_congr' fun _ =>
      (show ∀ a b, S2 a a b ↔ (a=1 → b=1) by unfold S2; decide) _ _
  have weak (i j k) : (∀ t, S2 (w i t) (w j t) (w k t)) ↔
      ones (w i) ∩ ones (w j) = ones (w j) ∩ ones (w k) ∧
      ones (w j) ∩ ones (w k) = ones (w k) ∩ ones (w i) := by
    simp only [Set.ext_iff,Set.mem_inter_iff,ones,Set.mem_ofPred_eq,← forall_and]
    exact forall_congr' fun _ => (show ∀ a b c, S2 a b c ↔
      ((a=1 ∧ b=1) ↔ (b=1 ∧ c=1)) ∧ ((b=1 ∧ c=1) ↔ (c=1 ∧ a=1)) by unfold S2; decide) _ _ _
  rw [tests S2 w _ (by unfold S2; decide) pair]
  simp only [weak]

/-- The last condition is a permutation of 001, 002 or 012. -/
theorem admissible_iff (w : ι → Fin n → Fin 3) :
    IsCode (Ak 2) w ↔ (∀ i j, {t | w i t = 0} ⊆ {t | w j t = 0} → i = j) ∧
      ∀ i j k, i ≠ j → j ≠ k → k ≠ i → ∃ t,
        (w i t = 0 ∧ w j t ≠ w k t) ∨ (w j t = 0 ∧ w i t ≠ w k t) ∨
        (w k t = 0 ∧ w i t ≠ w j t) := by
  have pair (i j) : (∀ t, Ak 2 (w i t) (w i t) (w j t)) ↔
      {t | w i t = 0} ⊆ {t | w j t = 0} := by
    rw [Set.subset_def]
    exact forall_congr' fun _ =>
      (show ∀ a b, Ak 2 a a b ↔ (a=0 → b=0) by unfold Ak; decide) _ _
  have weak : ∀ a b c, (¬Ak 2 a b c) ↔
      (a=0 ∧ b≠c) ∨ (b=0 ∧ a≠c) ∨ (c=0 ∧ a≠b) := by unfold Ak; decide
  rw [tests (Ak 2) w _ (by unfold Ak; decide) pair]
  simp only [not_forall,weak]

end Shannon
