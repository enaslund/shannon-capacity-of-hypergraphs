module

public import Shannon.Collect

@[expose] public section

/-!
# The shape of the three parts of a long row

The width of the continuation is the lower envelope of three
affine functions. Consequently two endpoint widths can be charged
against twice the width at the midpoint. An initial part of the
upper interval can also be covered by increasing the requirement
on the divided letters in a range twice as long.
-/

namespace Shannon.Row
noncomputable section
open Set Filter Topology

structure Shape (α : Type) where
  x : α
  a : α
  J : α
  W : α
  φ : α
  c : α
  ν : α

namespace Shape
variable (S : Shape ℝ) (p : Law) (m : ℝ)

def envelope (w : ℝ) := S.φ + p.K*w
def line (w : ℝ) := S.c+m*w
def V (w : ℝ) := min (p.L (S.a+w)) (min (S.envelope p w) (S.line m w))

def top (v : ℝ) := p.C-2*S.V p m v + if v < S.ν then 0.15 else 0
def ask (w : ℝ) :=
  if w < 2*S.ν then p.C-S.V p m w+0.15
  else if w < 2*(S.J-1.5) then p.C-S.V p m w else p.C-S.envelope p w
def last (w : ℝ) := 2*p.L (S.a+w)-1

@[fun_prop] lemma continuous_env : Continuous (S.envelope p) := by unfold envelope; fun_prop
@[fun_prop] lemma continuous_V : Continuous (S.V p m) := by unfold V line; fun_prop
@[fun_prop] lemma continuous_last : Continuous (S.last p) := by unfold last; fun_prop

lemma concave {x y z : ℝ} (h : x+y=2*z) :
    S.V p m x + S.V p m y ≤ 2*S.V p m z := by
  have h₁ := congrArg (p.K*·) h
  have h₂ := congrArg (m*·) h
  have h₃ := congrArg (p.B*·) h
  have h₄ := congrArg (p.g*·) h
  unfold V envelope line Law.L Law.b Law.A
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),
      mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  refine le_min ((add_le_add (min_le_left _ _) (min_le_left _ _)).trans_eq ?_)
    (le_min ((add_le_add (min_le_of_right_le (min_le_left _ _))
      (min_le_of_right_le (min_le_left _ _))).trans_eq ?_)
      ((add_le_add (min_le_of_right_le (min_le_right _ _))
        (min_le_of_right_le (min_le_right _ _))).trans_eq ?_)) <;> linarith

structure Fits : Prop where
  left : p.A S.x ≤ S.a
  lo : -0.5 < S.a
  hi : S.a+S.J ≤ p.b S.x
  size : 0 ≤ S.W
  wide : 2*(S.J-1.5) ≤ S.W
  cap : 2*S.W ≤ 1
  division : 1+S.W ≤ S.J
  initial : p.L (p.A S.x+3*p.d) ≤ 1
  stop : p.L (S.a+2*S.W) < 2
  start : p.L (S.a+S.W) < 1
  small : S.J ≤ 1.5 ∨ p.L (-1-2*S.a) ≤ 1
  endpt : S.φ ≤ p.Φ S.x S.a
  enough : S.J ≤ 1+S.W ∨ p.A S.x+3*p.d ≤ S.a+S.W

variable {p S}

def Fits.frame (d : S.Fits p) : Frame p where
  a := S.a
  J := S.J
  W := S.W
  V := S.V p m
  top := S.top p m
  ask := S.ask p m
  last := S.last p
  pos := d.size
  size := d.cap
  wide := d.wide
  concave _ _ _ _ _ _ := S.concave p m
  short x y w _ _ _ he := by
    right
    apply (add_le_add le_rfl (min_le_left _ _)).trans_eq
    unfold last Law.L Law.A Law.b
    linarith only [congrArg (p.B*·) he,congrArg (p.g*·) he]
  start _ h := (p.L_mono (add_le_add le_rfl h.2.le)).trans d.start.le
  ends x w v hx _ hv he := by
    have hu := S.concave p m he
    have hh : w < 2*(S.J-1.5) := by linarith
    unfold top ask
    split_ifs <;> linarith

lemma Fits.good (d : S.Fits p) : (d.frame m).Good p S.x := by
  have he (w) : S.V p m w ≤ S.envelope p w := min_le_of_right_le (min_le_left _ _)
  have hs (w) : S.envelope p w ≤ p.Φ S.x (S.a+w) := by
    unfold envelope Law.Φ
    have hu := d.endpt
    unfold Law.Φ at hu
    linarith
  constructor
  · exact ⟨d.left,by change -1/2 ≤ S.a; linarith [d.lo],d.hi⟩
  · intro r _ h
    refine ⟨(p.L_mono h.le).trans d.initial,(he (r-S.a)).trans ?_⟩
    simpa using hs (r-S.a)
  · exact fun r _ h => (p.L_mono h.le).trans_lt d.stop
  · intro r hr h
    change S.a+1.5 < r at h
    change r ∈ Ioo S.a (S.a+S.J) at hr
    rcases d.small with ht|ht
    · linarith [hr.2]
    exact (p.L_mono (by unfold flip; linarith : flip r ≤ -1-2*S.a)).trans ht
  · intro w _ _
    change p.C-p.Φ S.x (S.a+w) ≤ S.ask p m w
    unfold ask
    split_ifs <;> linarith [he w,hs w]
  intro r hr h
  change r ∈ Ioo S.a (S.a+S.J) at hr
  change S.a+1+S.W < r at h
  rcases d.enough with ht|ht <;> linarith [hr.2]

end Shape
end
end Shannon.Row
