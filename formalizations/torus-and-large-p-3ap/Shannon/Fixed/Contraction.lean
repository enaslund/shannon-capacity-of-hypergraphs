module

public import Shannon.Fixed.Pivots

@[expose] public section

/-! # Excluding a unique first occurrence of a sum -/

namespace Shannon.Dyad
open Finset
noncomputable section

variable {ι L : Type} [Fintype ι] [LinearOrder L] {q n : ℕ} [NeZero q]

private lemma factor (a b c u v w : ι → F) :
    (∑ t : ι × ι × ι, a t.1 * b t.2.1 * c t.2.2 *
      (u t.1 * v t.2.1 * w t.2.2)) =
    (∑ i, a i * u i) * (∑ j, b j * v j) * (∑ k, c k * w k) := by
  simp only [Fintype.sum_prod_type, mul_assoc]
  simp only [sum_mul_sum]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

def tests (P : Peak q) (X : ι → Space q n) (i : ι) (e : P.low n) := mono (X i) e.val

variable {X Y Z : ι → Space q n} {A B C : Finset ι} {r s t : ι → L}
  {i j k : ι} {P : Peak q}

theorem exclude (hq : ∃ h : ℕ, q = 2^h) (hi : Ready (tests P X) r A i)
    (hj : Ready (tests P Y) s B j) (hk : Ready (tests P Z) t C k)
    (eq : X i + Y j + Z k = -1)
    (only : ∀ x y z, x ∈ A ∧ r x ≤ r i → y ∈ B ∧ s y ≤ s j → z ∈ C ∧ t z ≤ t k →
      X x + Y y + Z z = -1 → x = i ∧ y = j ∧ z = k) : False := by
  classical
  obtain ⟨a,ha,ha',hu⟩ := hi
  obtain ⟨b,hb,hb',hv⟩ := hj
  obtain ⟨c,hc,hc',hw⟩ := hk
  have d : (∑ p : ι × ι × ι, a p.1 * b p.2.1 * c p.2.2 *
      (if X p.1 + Y p.2.1 + Z p.2.2 = -1 then (1:F) else 0)) = 1 := by
    rw [sum_eq_single_of_mem (i,j,k) (mem_univ _)]
    · simp [ha,hb,hc,eq]
    rintro ⟨x,y,z⟩ _ h
    by_contra! hn
    simp only [ne_eq,mul_eq_zero,not_or,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at hn
    obtain ⟨⟨⟨a₁,b₁⟩,c₁⟩,e⟩ := hn
    obtain ⟨rfl,rfl,rfl⟩ := only x y z (ha' _ a₁) (hb' _ b₁) (hc' _ c₁) e
    exact h rfl
  apply zero_ne_one (α := F)
  rw [← d]
  symm
  simp only [indicator hq,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro e _
  refine (factor a b c (fun i => mono (X i) (fun w => (e w).a))
    (fun j => mono (Y j) (fun w => (e w).b))
    (fun k => mono (Z k) (fun w => (e w).c))).trans ?_
  unfold tests at hu hv hw
  rcases P.hit e with h|h|h
  · rw [hu ⟨_,h⟩,zero_mul,zero_mul]
  · rw [hv ⟨_,h⟩,mul_zero,zero_mul]
  · rw [hw ⟨_,h⟩,mul_zero]

end
end Shannon.Dyad
