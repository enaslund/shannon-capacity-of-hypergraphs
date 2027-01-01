module

public import Capflower.Blocks
public import Capflower.Interpolation
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# The polynomial bound on finite codes

On a code the product of the factors `x + y + z + 1` over 𝔽₃ is the
diagonal tensor. In every monomial one word occurs in at most a third
of the positions. Contracting with the two annihilators gives 1 by the
diagonal property and 0 by the degree bound.
-/

namespace Shannon.Capflower
open Finset
private abbrev F := ZMod 3
variable {n : ℕ} {ι : Type} [Fintype ι]

def low (n : ℕ) := (univ : Finset (Fin n)).powerset.filter (fun s => 3 * s.card ≤ n)

private def test (f g : ι → F) (t : ι → ι → ι → F) :=
  ∑ i, ∑ j, ∑ k, f i * f j * g k * t i j k

private lemma test_sum {α : Type} (f g : ι → F) (s : Finset α) (t : α → ι → ι → ι → F) :
    test f g (fun i j k => ∑ a ∈ s, t a i j k) = ∑ a ∈ s, test f g (t a) := by
  simp only [test,mul_sum]
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun j _ => sum_comm

private lemma test_product (f g x y z : ι → F) :
    test f g (fun i j k => x i * y j * z k) =
      (∑ i, f i * x i) * (∑ j, f j * y j) * ∑ k, g k * z k := by
  have e (i j k : ι) : f i * f j * g k * (x i * y j * z k) =
      f i * x i * (f j * y j * (g k * z k)) := by ring
  simp_rw [test,e,← mul_sum,← sum_mul,mul_assoc]

private def value (w : ι → Fin n → Fin 3) (i : ι) (a : Fin n) : F := (w i a).val

private def tensor (w : ι → Fin n → Fin 3) (i j k : ι) :=
  ∏ a, ((value w i a + value w j a) + (value w k a + 1))

private lemma diagonal {w : ι → Fin n → Fin 3} (hw : IsCode CF w)
    (f g : ι → F) : test f g (tensor w) = ∑ i, f i * f i * g i := by
  classical
  have diag : ∀ a : Fin 3, (a.val : F) + a.val + (a.val + 1) = 1 := by decide
  have weak : ∀ a b c : Fin 3, (a.val : F) + b.val + (c.val + 1) ≠ 0 → CF a b c := by
    unfold CF
    decide
  have h (i j k : ι) : tensor w i j k = if i = j ∧ j = k then 1 else 0 := by
    split
    · next e => obtain ⟨rfl,rfl⟩ := e; simp [tensor,value,diag]
    · next e =>
      by_contra ne
      apply e
      apply hw
      intro a
      apply weak
      exact (prod_ne_zero_iff.mp ne) a (mem_univ _)
  simp [test,h,ite_and]

/-- At most twice the number of squarefree monomials of degree at most n/3. -/
theorem code_bound {w : ι → Fin n → Fin 3} (hw : IsCode CF w) :
    Fintype.card ι ≤ 2 * (low n).card := by
  classical
  let m (s : Finset (Fin n)) (i : ι) := ∏ j ∈ s, value w i j
  by_contra! many
  rw [← Fintype.card_coe] at many
  obtain ⟨f,g,hf,hg,hfg⟩ := two_annihilators (fun i (s : ↥(low n)) => m s i) many
  have vanishes (a b c : Finset (Fin n)) (size : a.card + b.card + c.card ≤ n) :
      test f g (fun i j k => m a i * m b j * m c k) = 0 := by
    have mem (s : Finset (Fin n)) (h : 3 * s.card ≤ n) : s ∈ low n := by simp [low,h]
    rw [test_product]
    rcases (show 3*a.card ≤ n ∨ 3*b.card ≤ n ∨ 3*c.card ≤ n by omega) with h|h|h
    · rw [hf ⟨a,mem a h⟩,zero_mul,zero_mul]
    · rw [hf ⟨b,mem b h⟩,mul_zero,zero_mul]
    · rw [hg ⟨c,mem c h⟩,mul_zero]
  have hz : test f g (tensor w) = 0 := by
    have expand (i j k : ι) : tensor w i j k =
        ∑ s ∈ univ.powerset, ∑ a ∈ s.powerset, ∑ c ∈ (univ \ s).powerset,
          m a i * m (s \ a) j * m c k := by
      rw [tensor,prod_add]
      refine sum_congr rfl fun s _ => ?_
      rw [prod_add,prod_add_one,sum_mul]
      simp only [m,mul_sum]
    unfold tensor at expand ⊢
    simp_rw [expand]
    rw [test_sum]
    refine sum_eq_zero fun s _ => ?_
    rw [test_sum]
    refine sum_eq_zero fun a ha => ?_
    rw [test_sum]
    refine sum_eq_zero fun c hc => vanishes _ _ _ ?_
    have h := card_le_card (mem_powerset.mp hc)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at h
    rw [card_sdiff_of_subset (mem_powerset.mp ha)]
    have := card_le_univ s
    simp only [Fintype.card_fin] at this
    have := card_le_card (mem_powerset.mp ha)
    omega
  rw [diagonal hw, hfg] at hz
  exact one_ne_zero hz

end Shannon.Capflower
