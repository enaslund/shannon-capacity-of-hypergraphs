module

public import Shannon.Targets

@[expose] public section

/-! # Integrating the two extra payments -/

namespace Shannon
noncomputable section
open Set Filter MeasureTheory intervalIntegral

lemma Stream.supplement (G : Stream) {l r : ℝ} {f g : ℝ → ℝ}
    (hl : l ≤ r) (hf : IntervalIntegrable f volume l r) (hg : Continuous g)
    (h : ∀ t ∈ Ioo (0:ℝ) 1, l < r → f (blend t l r)+g t ≤ G (blend t l r)) :
    (∫ x in l..r, f x) + (r-l)*mean g ≤ G.pay l r := by
  rcases hl.eq_or_lt with e|hr
  · simp [e,Stream.pay]
  let k x := g ((x-l)/(r-l))
  have hi : Continuous k := by unfold k; fun_prop
  have he (t) : k (blend t l r) = g t := by
    unfold k
    rw [blend_dist,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hr.ne')]
  have eq : (∫ x in l..r, k x) = (r-l)*mean g := by rw [← mean.change]; simp_rw [he]
  rw [← eq,← integral_add hf (hi.intervalIntegrable _ _)]
  apply G.bound hl (hf.add (hi.intervalIntegrable _ _))
  intro x hx
  obtain ⟨t,ht,rfl⟩ := exists_blend (Ioo_subset_Icc_self hx)
  rw [he]
  apply h _ _ hr
  exact ⟨lt_of_le_of_ne ht.1 (by rintro rfl; simp at hx),lt_of_le_of_ne ht.2
    (by rintro rfl; simp at hx)⟩

namespace Row

lemma initialPart_anti (k : ℝ) : Antitone (initialPart k) := by
  intro x y h; unfold initialPart; split_ifs <;> linarith

lemma initialPart_area (k : ℝ) {x y : ℝ} (h : x ≤ y) :
    (∫ t in x..y, initialPart k t) = min y k - min x k := by
  have early (a b : ℝ) (ha : a ≤ b) (hb : b ≤ k) :
      (∫ t in a..b, initialPart k t) = b-a := by
    trans ∫ _ in a..b, (1:ℝ)
    · apply integral_congr; rw [uIcc_of_le ha]
      exact fun _ ht => ite_eq_left (ht.2.trans hb)
    simp
  have late (a b : ℝ) (ha : a ≤ b) (hb : k ≤ a) :
      (∫ t in a..b, initialPart k t) = 0 := by
    trans ∫ _ in a..b, (0:ℝ)
    · apply intervalIntegral.integral_congr_ae; rw [uIoc_of_le ha]
      exact Eventually.of_forall fun _ ht => ite_eq_right (hb.trans_lt ht.1).not_ge
    simp
  rcases le_total y k with he|he
  · rw [min_eq_left he,min_eq_left (h.trans he),early _ _ h he]
  rw [min_eq_right he]
  rcases le_total k x with ht|ht
  · rw [min_eq_right ht,late _ _ h ht,sub_self]
  have hi := initialPart_anti k
  rw [min_eq_left ht,← integral_add_adjacent_intervals
    (hi.intervalIntegrable (a:=x) (b:=k)) hi.intervalIntegrable,early _ _ ht le_rfl,
    late _ _ he le_rfl,add_zero]

lemma bonus_anti : Antitone bonus.fn := by
  intro x y h
  exact add_le_add (mul_le_mul_of_nonneg_left (initialPart_anti _ h) (by norm_num))
    (mul_le_mul_of_nonneg_left (initialPart_anti _ h) (by norm_num))

end Row
end

namespace Row
open Set MeasureTheory intervalIntegral

def supplement (x : Exact) :=
  73/10000*min x (-611/10000) + 214/10000*min x (22/100)

def allowance (l r : Edge) :=
  max 0 (supplement r.bottom - supplement l.top)

noncomputable section
def totalExtra (x : ℝ) :=
  0.0073*min x (-0.0611) + 0.0214*min x 0.22

lemma total_mono : Monotone totalExtra := by
  intro x y h
  unfold totalExtra
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min h le_rfl) (by norm_num))
    (mul_le_mul_of_nonneg_left (min_le_min h le_rfl) (by norm_num))

lemma real_supplement (x) : (supplement x).real = totalExtra x.real := by
  norm_num [supplement,totalExtra]

lemma bonus_integral {x y : ℝ} (h : x ≤ y) :
    (∫ t in x..y, bonus.fn t) = totalExtra y - totalExtra x := by
  simp only [bonus]
  rw [integral_add ((initialPart_anti _).intervalIntegrable.const_mul _)
    ((initialPart_anti _).intervalIntegrable.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    initialPart_area _ h,initialPart_area _ h]
  unfold totalExtra; ring

lemma allowance_le {l r : Edge} {v} (hv : v ∈ Icc (0:ℝ) 1) (h : l.eval v ≤ r.eval v) :
    (allowance l r).real ≤ ∫ t in l.eval v..r.eval v, bonus.fn t := by
  rw [bonus_integral h,allowance,Exact.real_max,Exact.real_sub,real_supplement,
    real_supplement]
  exact max_le (by simpa using sub_nonneg.mpr (total_mono h))
    (sub_le_sub (total_mono (r.lower hv)) (total_mono (l.upper hv)))

end
end Row
end Shannon
