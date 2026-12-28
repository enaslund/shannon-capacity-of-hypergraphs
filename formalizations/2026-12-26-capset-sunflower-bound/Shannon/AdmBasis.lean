module

public import Shannon.AdmOffer

@[expose] public section

/-!
# Stability of signed auxiliary contacts

A class calculation can use a different temporary valuation at each
row. Auxiliary points depend only on the physical inputs, so a single
choice of all auxiliary points works throughout.
-/

namespace Shannon.Adm.Partition
open Tensor Reverse

variable {y z : ℕ → ℝ} {u : ℝ}

lemma OK.fixed_change {a b : ℕ} (h : OK y (frac a b) u) :
    OK z (frac a b) u := by
  refine ⟨h.1,fun hp => ⟨(h.2 hp).1,fun _ n w => ?_⟩⟩
  have g := (h.2 hp).2 hp n w
  change w.value y ≤ w.value y + _ at g
  apply le_add_of_nonneg_right
  linarith only [g]

lemma OK.change {x : Hint} {i : ℕ} (h : OK y (atVar x i) u)
    (e : Agrees y z) : OK z (atVar x i) u := by
  refine ⟨h.1,fun hp => ⟨(h.2 hp).1,fun _ n w => ?_⟩⟩
  have hi : i < 2^12 := by
    by_contra he
    unfold atVar Price.direct at hp
    simp only [ite_eq_right he] at hp
    omega
  have g := (h.2 hp).2 hp n w
  simp only [atVar,Price.direct,Ledger.value_input _ _ hi,e i] at g ⊢
  exact add_le_add le_rfl (le_of_add_le_add_left g)

lemma Tracks.aux_change {s : Book} {i : ℕ} {p : Tr ℝ}
    (h : Tracks y (s.aux i) p) (e : Agrees y z) : Tracks z (s.aux i) p := by
  cases i with
  | zero => exact ⟨h.1.change e,h.2.1.change e,h.2.2.change e⟩
  | succ i =>
    simp only [Book.aux,Book.offer] at h ⊢
    split at h
    next hr =>
      rw [ite_eq_left hr]
      simp only [choose,point] at h ⊢
      split_ifs at h ⊢ <;>
        refine ⟨h.1.change e,?_,?_⟩ <;>
        first | exact h.2.1.change e | exact h.2.2.change e |
          exact h.2.1.fixed_change | exact h.2.2.fixed_change
    next hr =>
      rw [ite_eq_right hr]
      exact ⟨h.1.fixed_change,h.2.1.fixed_change,h.2.2.fixed_change⟩

end Shannon.Adm.Partition
