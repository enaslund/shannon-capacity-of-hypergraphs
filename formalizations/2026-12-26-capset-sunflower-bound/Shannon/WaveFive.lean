module

public import Shannon.WaveBoard

@[expose] public section

/-!
# Two ternary and three ordered positions for the finite signed value

Both principal branches combine a marked ternary position with a
second one. They use the two trits in opposite orders. The middle
subtree is shared. Positive signs have equal weight, so several
subtrees are paid exactly by homogeneity.
-/

noncomputable section
namespace Shannon.Axial.Wave
open Tensor Target

variable {V : Global cap} {h : ℝ}

def orders5 (i j k : Contact V) (h : ℝ) :=
  let u := j.v
  let w := k.v
  let a := S V (u*h) (h+u)
  let b := h/j.y
  let d := S V (w*h) (h+w)
  let e := h/k.y
  let g := capacity C3*h
  let t := K V a a b
  let l := S V (w*t) (S V (u*g) (S V (2*h) (h+2)+u)+w)
  let r₀ := K V (S V (u*e) (d+u)) (S V (u*e) (d+u)) (S V (w*a) b)
  let r₁ := S V (w*t) (S V (u*g) (g+u)+w)
  let left := S V (2*l) (r₀+2)
  let right := S V (2*r₀) (r₁+2)
  i.y*j.y*k.y / capacity C3^2 * S V (i.v*left) (right+i.v)

set_option maxHeartbeats 1300000 in
theorem orders5_le (i j k : Contact V) (hh : 0 < h) :
    orders5 i j k h ≤ A V 1 h h := by
  have p := Board.plus V 1 hh
  have m := Board.minus V 1 hh
  have a := m.insertBit p (by decide) one_pos j.vp
  have b := p.ordered m j.vp
  have d := m.insertBit p (by decide) one_pos k.vp
  have e := p.ordered m k.vp
  have g := p.ternary m
  have g' := m.ternary p
  have g₁ := m.insertTrit p (by decide) one_pos
  have t := a.ternary b
  have l := (t.insertBit (g.insertBit g₁ (by decide) one_pos j.vp).swap
    (by decide) one_pos k.vp).swap
  have r₀ := (e.insertBit d (by decide) one_pos j.vp).swap.ternary (a.ordered b k.vp)
  have r₁ := (t.insertBit (g.insertBit g' (by decide) one_pos j.vp).swap
    (by decide) one_pos k.vp).swap
  have left := l.insertTrit r₀ (by decide) one_pos
  have right := (r₀.insertTrit r₁ (by decide) one_pos).swap
  have root := left.insertBit right (by decide) one_pos i.vp
  have cost := (Cost.ordered i).product ((Cost.ternary V).product
    ((Cost.ternary V).product ((Cost.ordered k).product
      ((Cost.ordered j).product (Cost.sign V one_pos hh)))))
  have h₁ := cost.bound root
  have f (x : Contact V) : S V (x.v*h) h = h/x.y := by
    simpa only [mul_one,x.value,mul_one_div,mul_comm h x.v] using scale V hh.le x.v 1
  have g₀ : K V h h h = capacity C3*h := by
    have e₀ : K V 1 1 1 = capacity C3 := by
      rw [K,ternary.eq V ⟨0,by norm_num⟩]
      exact exact_cap V
    rw [← e₀,mul_comm,K,K,← ternary.scale V _ hh.le]
    congr 1
    funext i
    fin_cases i <;> simp
  simp only [f,g₀,mul_one] at h₁
  have hp : 0 < capacity C3 := (V.pos cap).trans_eq (exact_cap V)
  have hi := i.yp
  have hj := j.yp
  have hk := k.yp
  dsimp only [orders5]
  rw [← le_div_iff₀' (by positivity : 0 < i.y*j.y*k.y / capacity C3^2)]
  refine h₁.trans_eq ?_
  field_simp

end Shannon.Axial.Wave
