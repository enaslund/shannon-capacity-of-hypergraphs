module

public import CompleteGraph.Progress.Scale

@[expose] public section

/-!
# Quadratic pieces

Use r ≥ s > 0 to bound the reciprocal gain at the two ends of a
segment, using the same lower line throughout. Integrating the linear
interpolant gives a quadratic change of variable. Its price can be
checked on the straight chord.
-/

noncomputable section
namespace Shannon.Complete.Growth.Curve
open Real

def lerp (a b t : ℝ) := (1-t)*a+t*b

lemma lerp_left (a b : ℝ) : lerp a b 0 = a := by simp [lerp]
lemma lerp_right (a b : ℝ) : lerp a b 1 = b := by simp [lerp]

lemma lerp_mem {a b t : ℝ} (h : a ≤ b) (ht : 0 ≤ t) (hu : t ≤ 1) :
    a ≤ lerp a b t ∧ lerp a b t ≤ b := by
  unfold lerp
  constructor <;> nlinarith

lemma lerp_le {a b c d t : ℝ} (h : a ≤ c) (k : b ≤ d) (ht : 0 ≤ t) (hu : t ≤ 1) :
    lerp a b t ≤ lerp c d t :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left k ht)

lemma lerp_pos {a b t : ℝ} (h : 0 < a) (k : 0 < b) (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 < lerp a b t := by
  have e := lerp_le (min_le_left a b) (min_le_right a b) ht hu
  rw [show lerp (min a b) (min a b) t = min a b by unfold lerp; ring] at e
  exact (lt_min h k).trans_le e

lemma reciprocal {r s A B t : ℝ} (hr : 1 ≤ A*r) (hs : 1 ≤ B*s)
    (hrs : s ≤ r) (h : A ≤ B) (ht : 0 ≤ t) (hu : t ≤ 1) :
    1 ≤ lerp A B t * lerp r s t := by
  have e := lerp_le hr hs ht hu
  rw [show lerp 1 1 t = 1 by unfold lerp; ring] at e
  refine e.trans ?_
  have g := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu))
    (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hrs))
  unfold lerp
  linarith only [g]

/-- An affine lower bound evaluated at depth j of the substitution. -/
def line (l h : ℝ) (j : ℕ) (x : ℝ) :=
  (h+(1-l)*(3^j*x - log 10/2))/6^j

lemma valid_line {l h : ℝ} (H : Profile l h) (j : ℕ) (x : ℝ) :
    line l h j x ≤ gain x := by
  unfold line
  rw [div_le_iff₀ (by positivity),mul_comm (gain x)]
  exact (H.gain_bound _).trans (iterate j x)

def slope (l : ℝ) (j : ℕ) := (1-l)*3^j/6^j

/-- The hypothesis on the endpoint slopes controls the rate of change
even when the initial deficit x lies to the right of the segment. -/
lemma priced_line {l h a b r s t x : ℝ} {j : ℕ} (H : Profile l h) (hl : l ≤ 1)
    (hab : a ≤ b) (hr : 1 ≤ line l h j a * r) (hs : 1 ≤ line l h j b * s)
    (hrs : s ≤ r) (pos : 0 < s)
    (left : 3 ≤ 2*slope l j*a*r) (right : 3 ≤ 2*slope l j*b*s)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hx : 0 < x) (zx : lerp a b t ≤ x) :
    2*x + 3*(x-lerp a b t) ≤ 2*x*gain x*lerp r s t := by
  have side : line l h j a ≤ line l h j b :=
    div_le_div_of_nonneg_right (add_le_add_right
      (mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left hab (by positivity)) le_rfl) (sub_nonneg.mpr hl)) _)
      (by positivity)
  have base := reciprocal hr hs hrs side ht hu
  rw [show lerp (line l h j a) (line l h j b) t = line l h j (lerp a b t) by
    unfold line lerp; ring] at base
  have sn : 0 ≤ slope l j := by
    unfold slope
    have := sub_nonneg.mpr hl
    positivity
  have dn := (lerp_pos (pos.trans_le hrs) pos ht hu).le
  have add : 3 ≤ 2*slope l j*x*lerp r s t := by
    have u := lerp_le left right ht hu
    rw [show lerp 3 3 t = 3 by unfold lerp; ring] at u
    have diff := mul_nonneg (mul_nonneg sn (mul_nonneg ht (sub_nonneg.mpr hu)))
      (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hrs))
    have diff' := mul_nonneg (mul_nonneg sn (sub_nonneg.mpr zx)) dn
    unfold lerp at *
    linarith only [u,diff,diff']
  have up := mul_le_mul_of_nonneg_right (valid_line H j x) dn
  rw [show line l h j x =
    line l h j (lerp a b t) + slope l j*(x-lerp a b t) by unfold line slope; ring] at up
  linarith only [mul_le_mul_of_nonneg_left base hx.le,
    mul_le_mul_of_nonneg_left up hx.le,mul_le_mul_of_nonneg_right add (sub_nonneg.mpr zx)]

def quad (v d r s t : ℝ) :=
  v + d * ((1-t)*s + (1-t)^2*(r-s)/2)

lemma quad_chord {u v d r s t : ℝ} (hd : 0 ≤ d) (hrs : s ≤ r)
    (endpoints : u = v + d * (r+s)/2) (ht : 0 ≤ t) (hu : t ≤ 1) :
    quad v d r s t ≤ lerp u v t := by
  rw [endpoints,quad,lerp]
  linarith only [mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hrs))
    (mul_nonneg ht (sub_nonneg.mpr hu))]

lemma quad_step {v d r s t w : ℝ} (hd : 0 ≤ d) (hrs : s ≤ r) :
    d*(t-w)*lerp r s t ≤ quad v d r s w - quad v d r s t := by
  unfold quad lerp
  linarith only [mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hrs)) (sq_nonneg (t-w))]


theorem segment {a b u v r s : ℝ} (ha : 0 < a) (hab : a < b)
    (hv : 0 < v) (hs : 0 < s) (hrs : s ≤ r)
    (endpoints : u = v + (b-a) * (r+s)/2)
    (cost : ∀ t, 0 ≤ t → t ≤ 1 → lerp a b t * (lerp u v t)^p < 9.36)
    (slow : 3*b*r ≤ 2*v)
    (speed : ∀ t x, 0 ≤ t → t ≤ 1 → 0 < x → lerp a b t ≤ x →
      2*x + 3*(x-lerp a b t) ≤ 2*x*gain x*lerp r s t) :
    Curve a b u v := by
  have d := sub_pos.mpr hab
  let z (x : ℝ) := (x-a)/(b-a)
  let f (x : ℝ) := quad v (b-a) r s (z x)
  have zl {x} (h : a ≤ x) : 0 ≤ z x := div_nonneg (sub_nonneg.mpr h) d.le
  have zu {x} (h : x ≤ b) : z x ≤ 1 :=
    (div_le_one d).mpr (sub_le_sub h le_rfl)
  have at_z (x : ℝ) : (b-a)*z x = x-a := mul_div_cancel₀ _ d.ne'
  have lerp_z (x : ℝ) : lerp a b (z x) = x := by
    unfold lerp
    linarith only [at_z x]
  have pf (x : ℝ) (xb : x ≤ b) : 0 < f x := by
    have h₁ := sub_nonneg.mpr (zu xb)
    have h₂ := sub_nonneg.mpr hrs
    unfold f quad
    positivity
  have change (x y : ℝ) : (x-y)*lerp r s (z x) ≤ f y - f x := by
    have g := quad_step (v := v) (t := z x) (w := z y) d.le hrs
    rw [mul_sub,at_z,at_z,sub_sub_sub_cancel_right] at g
    exact g
  refine ⟨f,?_,?_,fun x _ xb => pf x xb,?_,?_,?_,?_⟩
  · simp [f,z,quad]; linarith only [endpoints]
  · simp [f,z,quad,div_self d.ne']
  · intro x ax xb
    have h := cost (z x) (zl ax) (zu xb)
    rw [lerp_z] at h
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (rpow_le_rpow (pf x xb).le
      (quad_chord d.le hrs endpoints (zl ax) (zu xb)) p_pos.le) (ha.trans_le ax).le) h
  · intro x y ay yx xb
    exact sub_nonneg.mp (le_trans (mul_nonneg (sub_nonneg.mpr yx)
      (lerp_pos (hs.trans_le hrs) hs (zl (ay.trans yx)) (zu xb)).le) (change x y))
  · intro x ax xb
    have hx := ha.trans_le ax
    have hz := zl ax
    have hr := speed (z x) x hz (zu xb) hx (lerp_z x).le
    rw [lerp_z] at hr
    have h₁ : lerp r s (z x) ≤ r := by
      unfold lerp
      linarith only [mul_nonneg hz (sub_nonneg.mpr hrs)]
    have h₂ : v ≤ f x := by
      unfold f quad
      have := sub_nonneg.mpr (zu xb)
      have := sub_nonneg.mpr hrs
      exact le_add_of_nonneg_right (by positivity)
    have h₃ : 1 ≤ gain x*r := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (gain_nn x))
      apply le_of_mul_le_mul_left _ (show 0 < 2*x by positivity)
      linarith only [hr]
    have h₄ : 3*x*r ≤ 2*f x := by
      linarith only [h₂,slow,mul_le_mul_of_nonneg_right xb (hs.trans_le hrs).le]
    linarith only [mul_le_mul_of_nonneg_left h₃ hx.le,
      mul_le_mul_of_nonneg_right h₄ (gain_nn x)]
  · intro x y w ay yw wb wx hx
    let m := (y+w)/2
    have am : a ≤ m := by dsimp [m]; linarith only [ay,yw]
    have mw : m ≤ w := by dsimp [m]; linarith only [yw]
    have e := speed (z m) x (zl am) (zu (mw.trans wb)) hx
      ((lerp_z m).le.trans (mw.trans wx))
    rw [lerp_z] at e
    have mid : z m = (z y+z w)/2 := by unfold z m; ring
    have area : f y-f w = (w-y)*lerp r s (z m) := by
      rw [mid,show w-y = (b-a)*(z w-z y) by rw [mul_sub,at_z,at_z]; ring]
      unfold f quad lerp
      ring
    rw [area]
    have h := mul_le_mul_of_nonneg_left e (sub_nonneg.mpr yw)
    unfold m at *
    linarith only [h]

end Shannon.Complete.Growth.Curve
