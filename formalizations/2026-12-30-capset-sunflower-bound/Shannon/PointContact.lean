module

public import Shannon.ShortArms

@[expose] public section

/-!
# A point price with a known supporting line

For each binary contact, solve the point inequality on its supporting
line. Taking the largest solution on a prefix of the grid gives a
point bound and a lower estimate for the slope at all larger inputs.
-/

noncomputable section
namespace Shannon.Axial
open Tensor Target Layer Layer.Active
variable {V : Global cap}

namespace Contact
variable (u : Contact V)

def left := u.p/u.x
def right := (1-u.p)/u.y
def fixed := u.left/(2-u.right)

lemma left_pos : 0 < u.left := div_pos u.p_pos u.xp
lemma right_pos : 0 < u.right := div_pos u.other u.yp
lemma right_le : u.right ≤ 1 := (div_le_one u.yp).mpr u.py
lemma ratio_pos : 0 < 2-u.right := by linarith [u.right_le]

lemma at_one (q : ℝ) (hq : 0 < q) : u.left + u.right*q ≤ S V 1 q := by
  simpa only [left,right,mul_one] using u.line zero_le_one hq

lemma fixed_le {q : ℝ} : u.fixed ≤ q ↔ u.left+u.right*q ≤ 2*q := by
  rw [fixed,div_le_iff₀ u.ratio_pos]
  constructor <;> intro h <;> linarith only [h]

lemma fixed_eq : u.left + u.right*u.fixed = 2*u.fixed := by
  have h : u.fixed * (2-u.right) = u.left := div_mul_cancel₀ _ u.ratio_pos.ne'
  linarith only [h]

lemma fixed_small (h : capacity C3 ≤ 9/4) : u.fixed ≤ 5/8 := by
  rw [fixed_le]
  have e := (u.line (by norm_num : (0:ℝ) ≤ 2) zero_lt_one).trans ((two V).trans h)
  change u.left * 2 + u.right * 1 ≤ 9/4 at e
  linarith only [u.right_le,e]

lemma left_mul : u.left*u.x = u.p := div_mul_cancel₀ _ u.xp.ne'
lemma right_mul : u.right*u.y = 1-u.p := div_mul_cancel₀ _ u.yp.ne'

lemma right_anti {v : Contact V} (e : u.p ≤ v.p) : v.right ≤ u.right := by
  have a : u.left*v.x + u.right*v.y ≤ 1 := (u.line v.xp.le v.yp).trans v.unit.le
  have b : v.left*u.x + v.right*u.y ≤ 1 := (v.line u.xp.le u.yp).trans u.unit.le
  by_contra! h
  have c : v.left < u.left := by
    by_contra! p
    linarith only [b,u.left_mul,u.right_mul,mul_le_mul_of_nonneg_right p u.xp.le,
      mul_lt_mul_of_pos_right h u.yp]
  have x : u.x < v.x := by
    by_contra! p
    linarith only [e,u.left_mul,v.left_mul,mul_le_mul_of_nonneg_left p u.left_pos.le,
      mul_lt_mul_of_pos_right c v.xp]
  have y : v.y < u.y := by
    by_contra! p
    linarith only [e,u.right_mul,v.right_mul,mul_le_mul_of_nonneg_left p v.right_pos.le,
      mul_lt_mul_of_pos_right h u.yp]
  linarith only [a,b,u.left_mul,v.left_mul,u.right_mul,v.right_mul,
    mul_lt_mul_of_pos_right c (sub_pos.mpr x),mul_lt_mul_of_pos_right h (sub_pos.mpr y)]

end Contact

structure PointLine (V : Global cap) (q b : ℝ) : Prop where
  lo : 1/4 ≤ q
  hi : q ≤ 5/8
  pos : 0 < b
  le : b ≤ 1
  line : ∀ t > 0, q ≤ t → 2*q + b*(t-q) ≤ S V 1 t
  half : 1/2 ≤ q
  short : ∀ t > 0, t ≤ q → q + t ≤ S V 1 t

theorem point_line (V : Global cap) (h : capacity C3 ≤ 9/4) (t : ℕ → Contact V)
    (m : ℕ) (hm : 1/2 ≤ (t m).p) :
    ∃ q, PointLine V q (t m).right ∧ PointBound V q ∧
      ∀ i ≤ m, (t i).p ≤ (t m).p → (t i).left + (t i).right*q ≤ 2*q := by
  let s := (Finset.range (m+1)).filter fun i => (t i).p ≤ (t m).p
  have mem : m ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),le_rfl⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image s (fun i => (t i).fixed) ⟨m,mem⟩
  let q := (t i).fixed
  have lo : 1/4 ≤ q := by
    refine le_trans ?_ (hmax m mem)
    rw [Contact.fixed,le_div_iff₀ (t m).ratio_pos]
    have a : (t m).p ≤ (t m).left := by
      rw [Contact.left,le_div_iff₀ (t m).xp]
      exact mul_le_of_le_one_right (t m).p_pos.le (t m).x_le
    linarith only [(t m).right_pos,hm,a]
  obtain ⟨x,hx,_,p,b⟩ := Layer.point_max V
  by_cases hh : 1/2 ≤ q
  swap
  · have h₀ (v : ℝ) (hv : 0 < v) : 1/2 + v ≤ S V 1 v := by
      have j := (endpointLaws V).sun_estimate 1 v zero_le_one hv.le
      linarith only [j,(endpointLaws V).slope_lower]
    refine ⟨1/2,⟨by norm_num,by norm_num,(t m).right_pos,(t m).right_le,?_,le_rfl,?_⟩,
      b _ (by assumption),?_⟩
    · intro v hv he
      linarith only [h₀ _ hv,mul_le_of_le_one_left (sub_nonneg.mpr he) (t m).right_le]
    · exact fun v hv _ => h₀ v hv
    intro j le p
    exact (t j).fixed_le.mp ((hmax j (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),p⟩)).trans (le_of_not_ge hh))
  refine ⟨q,⟨lo,(t i).fixed_small h,(t m).right_pos,(t m).right_le,?_,hh,?_⟩,
    b _ ((t i).fixed_le.mpr (((t i).at_one x (by linarith)).trans p)),?_⟩
  · intro r hr e
    refine le_trans ?_ ((t i).at_one _ hr)
    have l := (t i).right_anti (Finset.mem_filter.mp hi).2
    change (t m).right ≤ _ at l
    have c : (t i).left + (t i).right*q = 2*q := (t i).fixed_eq
    linarith only [mul_le_mul_of_nonneg_right l (sub_nonneg.mpr e),c]
  · intro v hv hq
    refine le_trans ?_ ((t i).at_one _ hv)
    have c : (t i).left + (t i).right*q = 2*q := (t i).fixed_eq
    linarith only [c,mul_le_mul_of_nonneg_right (t i).right_le (sub_nonneg.mpr hq)]
  · intro j le p
    exact (t j).fixed_le.mp (hmax j (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),p⟩))

end Shannon.Axial
