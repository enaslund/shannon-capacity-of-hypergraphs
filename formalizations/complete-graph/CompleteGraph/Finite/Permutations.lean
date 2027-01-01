module

public import CompleteGraph.Finite.Entropy
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# Relabeling a column list without replacement

Force the distinguished letter x into position zero of a random
permutation. If the marked color occurs k times, the observed coloring
has the uniform law conditioned on an event of probability k/n.
-/

noncomputable section
namespace Shannon.Complete.FiniteColumns
open Trial Finset Equiv

abbrev Permutation (n : ℕ) := Equiv.Perm (Fin n)
abbrev Painting (n : ℕ) := Fin n → Color

variable {n : ℕ}

def count (v : Painting n) (c : Color) :=
  Table.sumN fun i => if v i = c then 1 else 0

theorem count_eq (v : Painting n) (c : Color) :
    count v c = Fintype.card {i // v i = c} := by
  rw [count,Table.sumN_eq,sum_boole,Fintype.card_subtype,Nat.cast_id]

theorem reorder (v u : Painting n) (h : ∀ c, count v c = count u c) :
    ∃ τ : Permutation n, ∀ i, u (τ i) = v i := by
  let e (c : Color) : {i // v i = c} ≃ {i // u i = c} :=
    Fintype.equivOfCardEq (by rw [← count_eq,← count_eq,h])
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

variable [NeZero n]

def hit (x : Fin n) (σ : Permutation n) : Permutation n := swap (σ x) 0 * σ

@[simp] theorem hit_zero (x : Fin n) (σ : Permutation n) : hit x σ x = 0 := by
  simp [hit]

private lemma swap_iff (j i : Fin n) : swap j 0 i = 0 ↔ i = j := by
  simpa only [swap_apply_left] using (swap j 0).injective.eq_iff (a := i) (b := j)

lemma forced (x : Fin n) (f : Permutation n → ℝ) :
    ∑ σ : Permutation n, f (hit x σ) = n * ∑ σ, if σ x = 0 then f σ else 0 := by
  have h (j : Fin n) :
      (∑ σ : Permutation n, if σ x = j then f (swap j 0 * σ) else 0) =
      ∑ σ, if σ x = 0 then f σ else 0 := by
    apply Fintype.sum_equiv (Equiv.mulLeft (swap j 0))
    intro σ
    change (if σ x = j then _ else _) = if (swap j 0 * σ) x = 0 then _ else _
    simp only [Perm.mul_apply,swap_iff]
    rfl
  calc
    _ = ∑ j, ∑ σ : Permutation n, if σ x = j then f (swap j 0 * σ) else 0 := by
      rw [sum_comm]
      simp [hit]
    _ = _ := by simp_rw [h]; simp

lemma fixed_color (x : Fin n) (v : Painting n) (f : Painting n → ℝ) (j : Fin n)
    (e : v j = v 0) :
    (∑ σ : Permutation n, if σ x = j then f (v ∘ σ) else 0) =
    ∑ σ : Permutation n, if σ x = 0 then f (v ∘ σ) else 0 := by
  apply Fintype.sum_equiv (Equiv.mulLeft (swap j 0))
  intro σ
  have hv : v ∘ (swap j 0 * σ : Permutation n) = v ∘ σ := by
    ext i
    simp only [Function.comp_apply,Perm.mul_apply,swap_apply_def]
    split_ifs <;> grind
  change (if σ x = j then _ else _) = if (swap j 0 * σ) x = 0 then f (v ∘ (swap j 0 * σ : Permutation n)) else _
  simp only [hv,Perm.mul_apply,swap_iff]

def masked (x : Fin n) (v : Painting n) (c : Color) (f : Painting n → ℝ) :=
  ∑ σ : Permutation n, if v (σ x) = c then f (v ∘ σ) else 0

theorem by_color (x : Fin n) (v : Painting n) (f : Painting n → ℝ) :
    masked x v (v 0) f =
      count v (v 0) * ∑ σ : Permutation n, if σ x = 0 then f (v ∘ σ) else 0 := by
  let L := univ.filter fun j => v j = v 0
  calc
    _ = ∑ j ∈ L, ∑ σ : Permutation n, if σ x = j then f (v ∘ σ) else 0 := by
      rw [sum_comm]
      simp [masked,L]
    _ = _ := by
      rw [sum_congr rfl fun j hj => fixed_color x v f j (mem_filter.mp hj).2]
      rw [sum_const,nsmul_eq_mul,count_eq,Fintype.card_subtype]

theorem conditioning (x : Fin n) (v u : Painting n) (h : ∀ c, count v c = count u c)
    (f : Painting n → ℝ) :
    (count u (v 0):ℝ) * ∑ σ, f (v ∘ hit x σ) = n * masked x u (v 0) f := by
  obtain ⟨τ,e⟩ := reorder v u h
  have eq : masked x v (v 0) f = masked x u (v 0) f := by
    apply Fintype.sum_equiv (Equiv.mulLeft τ)
    intro σ
    have p : u ∘ (τ * σ : Permutation n) = v ∘ σ := funext fun j => e _
    change _ = if u ((τ * σ) x) = v 0 then f (u ∘ (τ * σ : Permutation n)) else 0
    rw [p,Perm.mul_apply,e]
  rw [← eq,by_color,← h,forced x (fun σ => f (v ∘ σ)),mul_left_comm]

end Shannon.Complete.FiniteColumns
