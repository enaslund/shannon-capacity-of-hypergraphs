module

public import Shannon.TagProduct

@[expose] public section

/-!
# A binary erasure test

For k erased positions, k+1 independent equations suffice with probability
at least a half. The same equations will test all words of the same layer.
-/

noncomputable section
namespace Shannon.Layer.Tags
open Tensor Flags Active
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

abbrev Bits (n : ℕ) := Fin n → F
abbrev Map (n k : ℕ) := Bits n →ₗ[F] Bits (k+1)

variable {n k : ℕ}

private lemma constant (k : ℕ) (x : Bits (k+1)) :
    𝔼 b, ind (x = b) = 1/2^(k+1) := by
  have eq : ∑ b, ind (x = b) = 1 := by
    rw [Finset.sum_eq_single x]
    · simp [ind]
    · exact fun y _ ne => by simp [ind,Ne.symm ne]
    · simp
  rw [Finset.expect_eq_sum_div_card,eq]
  simp [Bits,ZMod.card]

private lemma collision (k : ℕ) {x : Bits n} (hx : x ≠ 0) :
    𝔼 M : Map n k, ind (M x = 0) = 1/2^(k+1) := by
  have ex : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
  obtain ⟨i,hi⟩ := ex
  have hi' : x i = 1 := (by decide : ∀ t : F, t ≠ 0 → t = 1) _ hi
  have eq (b : Bits (k+1)) :
      (𝔼 M : Map n k, ind (M x = 0)) = 𝔼 M : Map n k, ind (M x = b) := by
    let f : Map n k := (LinearMap.proj i : Form (Bits n)).smulRight b
    have a : f x = b := by change (x i) • b = b; rw [hi',one_smul]
    refine Fintype.expect_equiv (Equiv.addRight f) _ _ fun g => ?_
    change ind (g x = 0) = ind (g x + f x = b)
    simp [a]
  rw [← Fintype.expect_const (ι := Bits (k+1)) (𝔼 M : Map n k, ind (M x = 0))]
  refine (mean_eq eq).trans ?_
  rw [Finset.expect_comm]
  simp_rw [constant,Fintype.expect_const]

private def lift (s : Finset (Fin n)) (u : s → F) : Bits n :=
  fun i => if h : i ∈ s then u ⟨i,h⟩ else 0

def good (s : Finset (Fin n)) (M : Map n k) :=
  ∀ x : Bits n, (∀ i ∉ s, x i = 0) → M x = 0 → x = 0

lemma success (s : Finset (Fin n)) (hs : s.card = k) :
    1/2 ≤ 𝔼 M : Map n k, ind (good s M) := by
  let d := (Finset.univ.image (lift s)).erase 0
  have size : (d.card : ℝ) ≤ 2^k := by
    have e := (Finset.card_le_card (Finset.erase_subset 0 (Finset.univ.image (lift s)))).trans
      Finset.card_image_le
    simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_coe,hs,ZMod.card] at e
    exact_mod_cast e
  have fail (M : Map n k) :
      1 - ind (good s M) ≤ ∑ x ∈ d, ind (M x = 0) := by
    by_cases a : good s M
    · simp only [ind,a,↓reduceIte,sub_self]
      exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
    have na := a
    unfold good at na
    push Not at na
    obtain ⟨x,hx,hx',h⟩ := na
    have hd : x ∈ d := by
      refine Finset.mem_erase.mpr ⟨h,Finset.mem_image.mpr ⟨fun i => x i,Finset.mem_univ _,?_⟩⟩
      ext i
      by_cases hi : i ∈ s
      · simp [lift,hi]
      simp [lift,hi,hx i hi]
    simpa [ind,a,hx'] using Finset.single_le_sum
      (f := fun y => ind (M y = 0)) (fun _ _ => by unfold ind; split <;> norm_num) hd
  have a := mean_le fail
  rw [Finset.expect_sub_distrib,Fintype.expect_const,Finset.expect_sum_comm] at a
  have eq : (∑ x ∈ d, 𝔼 M : Map n k, ind (M x = 0)) = (d.card:ℝ)*(1/2^(k+1)) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun x hx => collision k (Finset.mem_erase.mp hx).1
  rw [eq] at a
  have b := a.trans (mul_le_mul_of_nonneg_right size (by positivity))
  rw [pow_succ] at b
  have h : (2:ℝ)^k*(1/(2^k*2)) = 1/2 := by field_simp
  linarith

def accept (s : Finset (Fin n)) (x : Bits n) (M : Map n k) (b : Bits (k+1)) :=
  s.card = k ∧ good s M ∧ M x = b

lemma rate (s : Finset (Fin n)) (x : Bits n) (hs : s.card = k) :
    1/4 * (1/2)^k ≤ 𝔼 M : Map n k, 𝔼 b : Bits (k+1), ind (accept s x M b) := by
  simp only [accept,hs,true_and,ind_and,← Finset.mul_expect,constant,← Finset.expect_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (success s hs) (by positivity : (0:ℝ) ≤ 1/2^(k+1)))
  rw [div_pow,one_pow,pow_succ]; field_simp; norm_num

end Shannon.Layer.Tags
