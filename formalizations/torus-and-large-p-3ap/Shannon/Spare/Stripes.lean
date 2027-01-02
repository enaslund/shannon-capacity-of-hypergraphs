module

public import Shannon.Mask
public import Shannon.Spare.Recursion

@[expose] public section

/-!
# Widths in the doubled-angle coordinate
-/

namespace Shannon.Probe.Mask.Stripe
open Set MeasureTheory Alphabet intervalIntegral
noncomputable section

def strip (l u j : ℝ) := band (l/2+j) (u/2+j)

lemma measurable (l u j) : MeasurableSet (strip l u j) := (band_open _ _).measurableSet

variable {l u j : ℝ} (hl : 0 ≤ l) (hu : u ≤ 2) (hj : j = 0 ∨ j = 1)

lemma disjoint (hl : 0 ≤ l) (hu : u ≤ 2) :
    Disjoint (strip l u 0) (strip l u 1) := by
  apply disjoint_left.mpr
  rintro _ ⟨r,⟨a,b⟩,rfl⟩ ⟨s,⟨c,d⟩,h⟩
  linarith [angle_inj (by linarith) (by linarith) h]

include hl hu hj in
lemma angle_value {r} (hr : r ∈ Ioo (l/2+j) (u/2+j)) :
    read (angle r) = 2*(r-j) := by
  have h : angle (2*j) = 0 := by rcases hj with rfl|rfl <;> simp [angle_two]
  unfold read
  rw [two_smul,← map_add,show r+r = 2*(r-j)+2*j by ring,map_add,h,add_zero]
  exact rep_angle ⟨by linarith [hr.1],by linarith [hr.2]⟩

include hl hu hj in
lemma at_strip {x} (hx : x ∈ strip l u j) :
    read x ∈ Ioo l u ∧ angle (read x/2+j) = x := by
  obtain ⟨r,hr,rfl⟩ := hx
  rw [angle_value hl hu hj hr,mul_div_cancel_left₀ _ (by norm_num),sub_add_cancel]
  exact ⟨⟨by linarith [hr.1],by linarith [hr.2]⟩,rfl⟩

lemma find {x : UnitAddCircle} (h : read x ∈ Ioo l u) (hl : 0 ≤ l) (hu : u ≤ 2) :
    x ∈ strip l u 0 ∪ strip l u 1 := by
  let r := rep 0 x
  have hr : r ∈ Ico (0:ℝ) 2 := by
    unfold r rep
    obtain ⟨a,b⟩ := frac_range (x-angle 0)
    constructor <;> linarith
  have he : angle r = x := angle_rep _ _
  obtain ⟨a,b⟩ := h
  have ht : angle (2*r) = angle (read x) := by
    unfold read
    rw [angle_rep,two_mul,map_add,he,two_smul]
  by_cases k : r < 1
  · have hr' := angle_inj (by linarith) (by linarith [hr.1]) ht
    exact .inl ⟨r,⟨by linarith,by linarith⟩,he⟩
  have h' : angle (2*r-2) = angle (read x) := by rw [map_sub,angle_two,sub_zero,ht]
  have hr' := angle_inj (by linarith [hr.2]) (by linarith) h'
  exact .inr ⟨r,⟨by linarith,by linarith⟩,he⟩

lemma payment {e n : ℝ} (he : 0 < e) (hn : 0 ≤ n) (hl : 0 ≤ l) (hu : l+n*e ≤ 2)
    (hj : j=0 ∨ j=1) (F : UnitAddCircle → ℝ) (g : ℝ → ℝ)
    (h : ∀ x ∈ strip l (l+n*e) j, F x = g ((read x-l)/e)) :
    ∫ x in strip l (l+n*e) j, F x = e/4 * ∫ t in (0:ℝ)..n, g t := by
  have hlo : l/2+j ≤ (l+n*e)/2+j := by linarith [mul_nonneg hn he.le]
  rw [strip,band_integral hlo (by linarith),
    integral_congr_Ioo_of_le (g := fun t => g (2/e*t+(-2*j-l)/e)) hlo ?_,
    integral_comp_mul_add g (by positivity),smul_eq_mul,
    show 2/e*(l/2+j)+(-2*j-l)/e = 0 by field_simp; ring,
    show 2/e*((l+n*e)/2+j)+(-2*j-l)/e = n by field_simp; ring]
  · rw [inv_div]; ring
  intro t ht
  dsimp only
  rw [h _ ⟨t,ht,rfl⟩,angle_value hl hu hj ht]
  congr 1
  ring

lemma ordered {U : Set UnitAddCircle} (hl : u ≤ l+1)
    (hU : ∀ x ∈ U, read x ∈ Ioo l u) :
    Staged (inside U) (fun x y z => (2:ℕ) • x = (2:ℕ) • y ∧
      read x = read y ∧ read y = read z) := by
  apply (Staged.measure read read_meas ?_).mono
  · exact fun _ _ _ a => ⟨read_eq a.2.1,a.2⟩
  rintro x y z ⟨hx,hy,hz,e⟩
  have he : angle (read x+read z) = angle (read y+read y) := by
    unfold read
    rw [map_add,map_add,angle_rep,angle_rep,angle_rep,← smul_add,← smul_add,e]
  obtain ⟨a,b⟩ := hU x hx
  obtain ⟨c,d⟩ := hU y hy
  obtain ⟨i,k⟩ := hU z hz
  linarith [angle_inj (by linarith) (by linarith) he]

end
end Shannon.Probe.Mask.Stripe
