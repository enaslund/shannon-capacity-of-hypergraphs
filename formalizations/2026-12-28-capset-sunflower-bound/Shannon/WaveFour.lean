module

public import Shannon.WaveBoard

@[expose] public section

/-!
# Four positions for the signed supporting line

On a subtree with unnormalized value r we keep the reciprocal charge
y of all its positions, and a coefficient d such that the normalized
value y*r is at least the common arm weight plus d times the center
weight. Inserting an extra center at the current position increases
the coefficient by the bonus at that position times y.
-/

noncomputable section
namespace Shannon.Axial.Wave
open Tensor Target

variable {V : Global cap} {c h : ℝ}

namespace Board

variable {α β : Type} [Zero β] {B : Board α β c} {p q : β → Bool} {y z d e : ℝ}

def Support (B : Board α β c) (V : Global cap) (p : β → Bool) (h y d : ℝ) :=
  0 < y ∧ ∃ r, B.Earn V p r ∧ d*c+h ≤ y*r

lemma Earn.base (A : B.Earn V p h) : B.Support V p h 1 0 :=
  ⟨one_pos,h,A,by simp⟩

lemma Support.ordered (L : B.Support V p h y d) (R : B.Support V q h y e)
    (u : Contact V) : (B.bit u.v).Support V (unite p q) h (u.y*y)
      (u.p*d + (1-u.p)*e) := by
  obtain ⟨hy,l,A,hl⟩ := L
  obtain ⟨_,r,C,hr⟩ := R
  refine ⟨mul_pos u.yp hy,_,A.ordered C u.vp,?_⟩
  linarith only [mul_le_mul_of_nonneg_left hl u.p_pos.le,
    mul_le_mul_of_nonneg_left hr u.other.le,
    mul_le_mul_of_nonneg_left (u.normalized A.pos.le C.pos) hy.le]

lemma Support.add [DecidableEq β] (L : B.Support V p h y d) (R : B.Support V q h y e)
    (g : Separated p q) (hc : 0 < c) (u : Contact V) :
    (B.bit u.v).Support V (attach p q) h (u.y*y)
      (u.p*d + (1-u.p)*e + bonus u*y) := by
  obtain ⟨hy,l,A,hl⟩ := L
  obtain ⟨_,r,C,hr⟩ := R
  refine ⟨mul_pos u.yp hy,_,A.insertBit C g hc u.vp,?_⟩
  unfold bonus
  linarith only [mul_le_mul_of_nonneg_left hl u.p_pos.le,
    mul_le_mul_of_nonneg_left hr u.other.le,
    mul_le_mul_of_nonneg_left (u.normalized A.pos.le (add_pos C.pos (mul_pos u.vp hc))) hy.le]

lemma Support.swap {u v : ℝ} {p : Bit × Bit × β → Bool}
    (L : ((B.bit u).bit v).Support V p h y d) (f : y = z) :
    ((B.bit v).bit u).Support V (switch p) h z d := by
  subst z
  obtain ⟨hy,r,A,hr⟩ := L
  exact ⟨hy,r,A.swap,hr⟩

end Board

def slope4 (i j k l : Contact V) :=
  let left := j.p*((1-k.p)*bonus l + bonus k*l.y) + (1-j.p)*l.p*bonus k + bonus j*k.y*l.y
  let right := l.p*j.p*bonus k + (1-l.p)*bonus k*j.y + bonus l*j.y*k.y
  bonus i*j.y*k.y*l.y + i.p*left + (1-i.p)*right

set_option maxHeartbeats 900000 in
theorem line4 (i j k l : Contact V) : Line V (slope4 i j k l) 0 := by
  apply equalArms
  intro c h hc hh
  have p := (Board.plus V c hh).base
  have m := (Board.minus V c hh).base
  have ak := m.add p (by decide) hc k
  have bk := p.ordered m k
  have al := m.add p (by decide) hc l
  have bl := p.ordered m l
  have x := (bl.add al (by decide) hc k).swap (mul_left_comm _ _ _)
  have y := ak.ordered bk l
  have left := x.add y (by decide) hc j
  have r := ak.ordered bk j
  have s := ((p.ordered m j).add (m.ordered p j) (by decide) hc k).swap
    (mul_left_comm _ _ _)
  have right := (r.add s (by decide) hc l).swap (mul_left_comm _ _ _)
  have root := left.add right (by decide) hc i
  obtain ⟨hy,w,W,hw⟩ := root
  have cost := (Cost.ordered i).product ((Cost.ordered j).product
    ((Cost.ordered l).product ((Cost.ordered k).product (Cost.sign V hc hh))))
  have pay := hw.trans (mul_le_mul_of_nonneg_left (cost.bound W) hy.le)
  refine le_trans (le_of_eq ?_) (pay.trans_eq ?_)
  · dsimp only [slope4]
    ring
  · have hi := i.yp
    have hj := j.yp
    have hk := k.yp
    have hl := l.yp
    field_simp

theorem fourorder (i j k l : Contact V) : slope4 i j k l ≤ rate V :=
  (line4 i j k l).le_rate

end Shannon.Axial.Wave
