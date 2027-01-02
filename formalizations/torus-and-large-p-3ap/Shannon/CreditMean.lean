module

public import Shannon.Switch

@[expose] public section

namespace Shannon.Row
noncomputable section
open Set

namespace Rebate
variable (R : Rebate) (p : Law) (F : Spline) (c x y a b : ℝ)

@[fun_prop] lemma cont_credit {X : Type} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => R.credit p (f x) (g x)) := by
  unfold credit stop finish primitive A B C; fun_prop

@[fun_prop] lemma cont_cost {X : Type} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => R.loss p F c (f x) (g x)) := by
  unfold loss area; fun_prop

lemma mix_limit (v) : R.limit p (blend v x y) = blend v (R.limit p x) (R.limit p y) := by
  unfold limit
  rw [p.mix_M]
  unfold finish blend; ring

def singleCredit :=
  Deg.boole (fun t => R.raw p (blend t x y) (blend t a b))

def twoCredits :=
  let u := R.limit p x
  let v := R.limit p y
  let w := switch a b u v
  let z := blend w x y
  let r := min (blend w a b) (blend w u v)
  w*R.singleCredit p x z (min a u) r+(1-w)*R.singleCredit p z y r (min b v)

lemma mean_area : mean (fun t => area p F (blend t x y) (blend t a b)) =
    F.avg 1 (p.A x+a) (p.A y+b)-F.avg 1 (p.A x) (p.A y) := by
  simp only [area,Law.mix_A,← blend_add]
  rw [mean.sub (by fun_prop) (by fun_prop),F.mean_integral,F.mean_integral]

def total :=
  (F.avg 1 (p.A x+a) (p.A y+b) - F.avg 1 (p.A x) (p.A y) -
    R.twoCredits p x y a b)/c

def debit :=
  let w := switch a b 0 0
  let z := blend w x y
  let r := max (blend w a b) 0
  w*R.total p F c x z (max a 0) r+(1-w)*R.total p F c z y r (max b 0)

namespace Smooth
variable {p R x y a b} (h : R.Smooth p)
include h

lemma single (hx : x ∈ inputs) (hy : y ∈ inputs)
    (hu : aligned a b (R.limit p x) (R.limit p y)) :
    mean (fun t => R.credit p (blend t x y) (blend t a b)) =
      R.singleCredit p x y (min a (R.limit p x)) (min b (R.limit p y)) := by
  rw [singleCredit,← (R.raw_deg p (Deg.segment _ _) (Deg.segment _ _)).integrate]
  apply mean.congr
  intro t ht
  rw [credit,h.at_stop (blend_mem ht hx hy),mix_limit,aligned.min_eq hu ht]
  rfl

lemma double (hx : x ∈ inputs) (hy : y ∈ inputs) (a b) :
    mean (fun t => R.credit p (blend t x y) (blend t a b)) = R.twoCredits p x y a b := by
  let u := R.limit p x
  let v := R.limit p y
  let w := switch a b u v
  have hw := switches a b u v
  have hz := blend_mem hw.mem hx hy
  have he : R.limit p (blend w x y) = blend w u v := R.mix_limit _ _ _ _
  have hl := h.single hx hz (a := a) (b := blend w a b) (by rw [he]; exact hw.left)
  have hr := h.single hz hy (a := blend w a b) (b := b) (by rw [he]; exact hw.right)
  rw [he] at hl hr
  rw [mean.split (by fun_prop) w]
  simp only [blend_assoc,blend_zero,blend_one]
  rw [hl,hr]
  rfl

lemma total_eq (hx : x ∈ inputs) (hy : y ∈ inputs) (a b) :
    mean (fun t => R.loss p F c (blend t x y) (blend t a b)) = R.total p F c x y a b := by
  unfold loss total
  rw [mean.div,mean.sub (by unfold area; fun_prop) (by fun_prop),mean_area,h.double hx hy]

lemma positive_part (hx : x ∈ inputs) (hy : y ∈ inputs)
    (hu : aligned a b 0 0) :
    mean (fun t => R.loss p F c (blend t x y) (max 0 (blend t a b))) =
      R.total p F c x y (max a 0) (max b 0) := by
  rw [← h.total_eq _ _ hx hy]
  apply mean.congr
  intro t ht
  rw [max_comm 0,← hu.max_eq ht,blend_same]

lemma cost_eq (hx : x ∈ inputs) (hy : y ∈ inputs) (a b) :
    mean (fun t => R.loss p F c (blend t x y) (max 0 (blend t a b))) =
    R.debit p F c x y a b := by
  let w := switch a b 0 0
  have hw := switches a b 0 0
  have hz := blend_mem hw.mem hx hy
  rw [mean.split (by fun_prop) w]
  simp only [blend_assoc,blend_zero,blend_one]
  rw [h.positive_part _ _ hx hz (by simpa only [blend_same] using hw.left),
    h.positive_part _ _ hz hy (by simpa only [blend_same] using hw.right)]
  rfl

lemma integral_eq (hx : x ∈ inputs) (hy : y ∈ inputs) (a b) :
    mean (fun t => R.loss p F c (blend t x y)
      (p.lost (blend t x y) (blend t a b))) =
    R.debit p F c x y (p.L x-a) (p.L y-b) := by
  simp only [Law.lost,Law.mix_L,← blend_sub,h.cost_eq F c hx hy]

end Smooth
end Rebate
end
end Shannon.Row
