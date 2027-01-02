module

public import F7AP.Operations

/-!
# Removing edges with a pair of scores

In each code retain words with the same total of each score. The
pointwise inequalities then have equal sums, so must all be sharp.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five
open Finset

abbrev Score := ℕ × ℕ

def center (s : Row Score) := 2 * ((s 2).1 + (s 2).2)
def outer (s : Row Score) := (s 0).1 + (s 4).1 + (s 1).2 + (s 3).2

/-- A certificate of the score inequality with a consequence in case of equality. -/
def Scored (s : Row Score) (P : Prop) : Prop :=
  center s ≤ outer s ∧ (center s = outer s → P)

instance (s : Row Score) (P : Prop) [Decidable P] : Decidable (Scored s P) := by
  unfold Scored
  infer_instance

theorem Scored.imp {s : Row Score} {P Q : Prop} (h : Scored s P) (f : P → Q) :
    Scored s Q := ⟨h.1, f ∘ h.2⟩

variable {α : Type} {n : ℕ}

theorem Same.scored {t : Row α} (h : Same t) (s : α → Score) {P : Prop} (hp : P) :
    Scored (fun i => s (t i)) P := by
  refine ⟨?_, fun _ => hp⟩
  unfold Same at h
  simp only [center, outer, h]
  omega

variable [Fintype α]

private def total (hn : 0 < n) (f : α → ℕ) (w : Fin n → α) :
    Fin (n * ((∑ a, f a) + 1)) :=
  ⟨∑ j, f (w j), by
    have h : ∑ j, f (w j) ≤ n * ∑ a, f a := by
      simpa using sum_le_card_nsmul univ (fun j => f (w j)) (∑ a, f a)
        (fun j _ => single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ (w j)))
    rw [Nat.mul_add, Nat.mul_one]
    omega⟩

/-- An edge can be replaced by its sharp case without lowering capacity. -/
theorem Model.score (X Y : Model α) (s : α → Score)
    (h : ∀ t, X.edge t → Scored (fun i => s (t i)) (Y.edge t)) : Y.val ≤ X.val := by
  let u a := (s a).1
  let v a := (s a).2
  apply val_le_poly X.nonneg 2 (C := ((∑ a, u a) + 1 : ℕ) * (↑((∑ a, v a) + 1 : ℕ) : ℝ))
  intro n hn C
  let π a := (total hn u (C.word a), total hn v (C.word a))
  have bound (p) : (Fintype.card {a // π a = p} : ℝ) ≤ X.val ^ n := by
    let w (a : {a // π a = p}) := C.word a.val
    have hw : IsCode X.edge w := by
      intro t e i
      let r (j : Fin n) (k : Fin 5) := s (w (t k) j)
      have hs (j) : Scored (r j) (Y.edge (fun k => w (t k) j)) := h _ (e j)
      have hu (k) : (∑ j, (r j k).1) = p.1.val :=
        congrArg (fun q => q.1.val) (t k).property
      have hv (k) : (∑ j, (r j k).2) = p.2.val :=
        congrArg (fun q => q.2.val) (t k).property
      have eq : (∑ j, center (r j)) = ∑ j, outer (r j) := by
        simp only [center, outer, ← mul_sum, sum_add_distrib, hu, hv]
        omega
      have sharp := (sum_eq_sum_iff_of_le (fun j _ => (hs j).1)).mp eq
      exact Subtype.ext (C.valid (fun k => (t k).val)
        (fun j => (hs j).2 (sharp j (mem_univ _))) i)
    exact (show Code X n from ⟨_, w, hw⟩).size_le hn
  refine (size_fibers C π bound).trans_eq ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  ring

end Shannon.Five
