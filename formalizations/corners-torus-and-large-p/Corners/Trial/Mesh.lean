module

public import Corners.Coding.Split

/-! # Uniform normalization on a mesh, including translated residue classes -/

@[expose] public section
noncomputable section
namespace Corners.Trial
open MeasureTheory Set Real Filter

structure Bell (f : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 < f t
  dec : ∀ x y, |x| ≤ |y| → f y ≤ f x
  int : Integrable f
  mass : ∫ t, f t = 1

variable {f : ℝ → ℝ}

lemma separated {I : Type} {S : Finset I} {t : I → ℝ} {h : ℝ} (hf : Bell f)
    (hh : 0 < h) (ht : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → h ≤ |t i - t j|) :
    ∑ i ∈ S, f (t i) ≤ 1/h + 2*f 0 := by
  let near := S.filter fun i => |t i| < h
  let far := S.filter fun i => ¬|t i| < h
  have few : (near.card:ℝ) ≤ 2 := by
    have k (A : Finset I) (hA : A ⊆ near)
        (hs : ∀ i ∈ A, ∀ j ∈ A, (0 ≤ t i ↔ 0 ≤ t j)) : A.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      obtain ⟨hi',hi₀⟩ := Finset.mem_filter.mp (hA hi)
      obtain ⟨hj',hj₀⟩ := Finset.mem_filter.mp (hA hj)
      by_contra he
      have h' := ht i hi' j hj' he
      rw [abs_lt] at hi₀ hj₀
      have hp := hs i hi j hj
      apply h'.not_gt
      rw [abs_lt]
      rcases le_or_gt 0 (t i) with ha|ha
      · constructor <;> linarith [hp.mp ha]
      · have hb := mt hp.mpr ha.not_ge
        constructor <;> linarith
    have l := k (near.filter fun i => 0 ≤ t i) (Finset.filter_subset _ _) fun i hi j hj =>
      iff_of_true (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have r := k (near.filter fun i => ¬0 ≤ t i) (Finset.filter_subset _ _) fun i hi j hj =>
      iff_of_false (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := near) (fun i => 0 ≤ t i)).symm.le.trans
      (Nat.add_le_add l r)
  let a i := if 0 ≤ t i then t i-h else t i
  let J i := Ico (a i) (a i+h)
  have mem {i} (hi : i ∈ far) {x} (hx : x ∈ J i) :
      (h ≤ t i ∧ t i-h ≤ x ∧ x < t i) ∨ (t i ≤ -h ∧ t i ≤ x ∧ x < t i+h) := by
    have hi' : h ≤ |t i| := le_of_not_gt (Finset.mem_filter.mp hi).2
    by_cases e : 0 ≤ t i
    · rw [abs_of_nonneg e] at hi'
      exact Or.inl ⟨hi',by simpa [J,a,e] using hx⟩
    · rw [abs_of_neg (lt_of_not_ge e)] at hi'
      exact Or.inr ⟨by linarith,by simpa [J,a,e] using hx⟩
  have dis : (far : Set I).PairwiseDisjoint J := by
    intro i hi j hj ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have r := ht i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 ne
    apply r.not_gt
    rw [abs_lt]
    rcases mem hi hx with h₁|h₁ <;> rcases mem hj hy with h₂|h₂ <;> constructor <;> linarith
  have bound (i) (hi : i ∈ far) : h * f (t i) ≤ ∫ x in J i, f x := by
    have m : (∫ _x in J i, f (t i)) = h * f (t i) := by
      rw [setIntegral_const,smul_eq_mul]
      simp [J,volume_real_Ico,hh.le]
    rw [← m]
    apply setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
      hf.int.integrableOn measurableSet_Ico
    intro x hx
    apply hf.dec
    rcases mem hi hx with h₁|h₁
    · rw [abs_of_nonneg (by linarith : 0 ≤ x),abs_of_nonneg (by linarith : 0 ≤ t i)]
      linarith
    · rw [abs_of_neg (by linarith : x < 0),abs_of_neg (by linarith : t i < 0)]
      linarith
  have h₁ : ∑ i ∈ near, f (t i) ≤ 2*f 0 := by
    apply (Finset.sum_le_sum (s := near) (fun i _ => hf.dec 0 (t i) (by simp))).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right few (hf.pos _).le
  have h₂ : ∑ i ∈ far, f (t i) ≤ 1/h := by
    rw [le_div_iff₀' hh,Finset.mul_sum]
    apply (Finset.sum_le_sum bound).trans
    rw [← integral_biUnion_finset far (fun _ _ => measurableSet_Ico) dis
      (fun _ _ => hf.int.integrableOn),← hf.mass,← setIntegral_univ (f := f) (μ := volume)]
    exact setIntegral_mono_set (t := univ) hf.int.integrableOn
      (Eventually.of_forall fun x => (hf.pos x).le) (Eventually.of_forall fun _ _ => trivial)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => |t i| < h)]
  exact (add_le_add h₁ h₂).trans_eq (add_comm _ _)

def point (m : ℕ) (a : ℝ) (z : ℤ) := a + z / (m:ℝ)

lemma mesh {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (hf : Bell f)
    (a : ℝ) (x : ZMod p) (S : Finset ℤ) (hS : ∀ z ∈ S, (z : ZMod p) = x) :
    ∑ z ∈ S, f (point m a z) ≤ (m:ℝ)/p + 2*f 0 := by
  rw [show (m:ℝ)/p = 1/((p:ℝ)/m) by rw [one_div,inv_div]]
  apply separated hf (by positivity)
  intro i hi j hj ne
  have e := ((ZMod.intCast_eq_intCast_iff j i p).mp ((hS _ hj).trans (hS _ hi).symm)).dvd
  have d := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr ne)) (show (p:ℤ) ∣ |i-j| by
    rcases le_total 0 (i-j) with h|h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact dvd_neg.mpr e)
  rw [point,point,add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_nonneg (show 0 ≤ (m:ℝ) by positivity)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast d) (Nat.cast_nonneg m)

end Corners.Trial
