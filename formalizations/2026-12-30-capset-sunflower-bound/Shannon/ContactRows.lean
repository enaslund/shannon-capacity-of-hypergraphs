module

public import Shannon.RankPower

@[expose] public section

/-!
# Rows from supporting lines

All ordinary contacts have unit price. We use these equations directly,
after averaging two of the three letters, and on a product of two
ternary lines projected to the difference of their letters.
-/

namespace Shannon.Axial
open Tensor Target Tangent

/-- Local constraints and comparisons between two contacts. -/
inductive LocalRow where
  | loX (i : ℕ)
  | loY (i : ℕ)
  | hiX (i : ℕ)
  | cap (i : ℕ)
  | tail (i : ℕ)
  | point (i : ℕ)
  | contact (i j : ℕ)
  | slope (i : ℕ)
  | pair (i : ℕ)
  | uniform (j : ℕ)
  | trit (i j : ℕ)
  | rare (i : ℕ) (p : Axes.Power)
  | mixed (i j : ℕ)
  | square (i j k l m : ℕ)

namespace LocalRow

variable (b : Book)

def price : LocalRow → Price
  | .loX i => share i * IX b i
  | .loY i => rest i * IY b i
  | .hiX i => X b i
  | .cap i => support b i (N 2) (N 1) * Price.inverse (ref b) 3
  | .tail i => rest i * ratio b i * Price.inverse (ref b) 2 + Y b i ^ 2
  | .point i => support b (pointIndex i) (N 1) (Price.direct (ref b) 0) *
      Price.inverse (ref b) 0 * Price.fixed 1 2
  | .contact i j => support b j (X b i) (Y b i)
  | .slope i => line b 2 (X b i) (Y b i)
  | .pair i => half (Grid.rest tritGrid i * IA b i)
  | .uniform j => triple b j (Price.inverse (ref b) 3) (Price.inverse (ref b) 3)
  | .trit i j => triple b j (TA b i) (TB b i)
  | .rare i p => Axes.power b p (TA b i) (TA b i) (TB b i)
  | .mixed i j => triple b j (half (TA b i + TB b i)) (TA b i)
  | .square i j k l m =>
    let a := TA b i
    let c := TB b i
    let d := TA b j
    let e := TB b j
    let x := triple b k (half (a*e+c*d)) (a*d)
    let y := triple b l (a*d) (c*e)
    triple b m x y

/-- On each off-diagonal, average the two mixed products before
pricing the last letter. The two original weights need not agree. -/
lemma projection (M : Market) {a c d e : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    let v := (a*e+c*d)/2
    K M.V (K M.V v v (a*d)) (K M.V v v (a*d)) (K M.V (a*d) (a*d) (c*e)) ≤
      K M.V a a c * K M.V d d e := by
  intro v
  have h := Trit.mixed M.V ha ha hc hd he
  rw [Trit.swap M.V (mul_pos ha he) (mul_pos ha hd),
    ← Trit.rotate M.V (mul_pos ha hd) (mul_pos ha he) (mul_pos hc hd)] at h
  apply le_trans _ h
  have t := balance M.V (mul_pos ha he).le (mul_pos hc hd).le (mul_pos ha hd)
  apply ternary.mono M.V
  · intro i
    fin_cases i <;> exact ternary.nonneg M.V _
  intro i
  fin_cases i
  · exact t
  · exact t
  · exact le_rfl

theorem valid (M : Market) (r : LocalRow) : M.Valid b (price b r) 1 := by
  cases r with
  | loX i =>
    apply ((M.weight b i).mul (M.ix b i)).mono
    rw [← div_eq_mul_inv,div_le_one (M.t i).xp]
    exact (M.t i).px
  | loY i =>
    apply ((M.other b i).mul (M.iy b i)).mono
    rw [← div_eq_mul_inv,div_le_one (M.t i).yp]
    exact (M.t i).py
  | hiX i => exact (M.x b i).mono (M.t i).x_le
  | cap i =>
    apply (((M.two b).support (M.one b) i).mul (M.gammaInv b)).mono
    rw [← div_eq_mul_inv,div_le_one (M.gamma b).pos]
    exact Target.two M.V
  | tail i =>
    have h : M.Valid b (Price.inverse (ref b) 2) (Axial.tail M.V)⁻¹ := M.inverse b 2
    apply ((((M.other b i).mul (M.vratio b i)).mul h).add ((M.y b i).pow 2)).mono
    rw [← div_eq_mul_inv,← le_sub_iff_add_le,div_le_iff₀ (M.continuation b).pos]
    linarith only [tail_step (M.t i)]
  | point i =>
    have h : M.Valid b (Price.inverse (ref b) 0) M.q⁻¹ := M.inverse b 0
    have p : M.Valid b (Price.fixed 1 2) (1/2) := by
      simpa using M.fixed b (by decide : 0 < 1) (by decide : 0 < 2)
    let j := pointIndex i
    have e := (((M.weight b j).mul (M.ix b j)).mul (M.one b)).add
      (((M.other b j).mul (M.iy b j)).mul (M.pointCost b))
    apply ((e.mul h).mul p).mono
    have r := M.bound i
    change (M.t j).left + (M.t j).right * M.q ≤ _ at r
    rw [Contact.left,Contact.right,div_eq_mul_inv,div_eq_mul_inv] at r
    rw [mul_one,← div_eq_mul_inv]
    linarith only [(div_le_iff₀ (M.pointCost b).pos).mpr r]
  | contact i j => exact ((M.x b i).support (M.y b i) j).mono (M.t i).unit.le
  | slope i => exact (line_ok b M 2 (M.x b i) (M.y b i)).mono (M.t i).unit.le
  | pair i =>
    apply (half_ok b M ((M.trOther b i).mul (M.ia b i))).mono
    rw [← div_eq_mul_inv,div_le_iff₀ (by norm_num : (0:ℝ) < 2),one_mul,
      div_le_iff₀ (M.tr i).ap]
    exact (M.tr i).pa
  | uniform j =>
    apply (triple_ok b M j (M.gammaInv b) (M.gammaInv b)).mono
    have h := Trit.scale M.V (M.gammaInv b).pos.le 1 1 1
    have e : K M.V 1 1 1 = capacity C3 :=
      (ternary.eq M.V ⟨0,one_pos⟩).trans (exact_cap M.V)
    rw [mul_one,e,inv_mul_cancel₀ (M.gamma b).pos.ne'] at h
    exact h.le
  | trit i j => exact (triple_ok b M j (M.trA b i) (M.trB b i)).mono (M.tr i).unit.le
  | rare i p =>
    exact (Axes.power_ok b M p (M.trA b i) (M.trA b i) (M.trB b i)).mono (M.tr i).unit.le
  | mixed i j =>
    have a := M.trA b i
    have c := M.trB b i
    apply (triple_ok b M j (half_ok b M (a.add c)) a).mono
    apply (balance M.V a.pos.le c.pos.le a.pos).trans
    rw [Trit.rotate M.V a.pos a.pos c.pos,(M.tr i).unit]
  | square i j k l m =>
    have a := M.trA b i
    have c := M.trB b i
    have d := M.trA b j
    have e := M.trB b j
    have x := triple_ok b M k (half_ok b M ((a.mul e).add (c.mul d))) (a.mul d)
    have y := triple_ok b M l (a.mul d) (c.mul e)
    apply (triple_ok b M m x y).mono
    apply (projection M a.pos c.pos d.pos e.pos).trans
    rw [(M.tr i).unit,(M.tr j).unit,one_mul]

end LocalRow
end Shannon.Axial
