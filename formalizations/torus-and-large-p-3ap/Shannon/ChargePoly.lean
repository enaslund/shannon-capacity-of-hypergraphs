module

public import Shannon.Approximation

@[expose] public section

/-! # The refund condition in two affine variables -/

namespace Shannon
noncomputable section
open Set

lemma segment_of_mem {x a b : ℝ} (hx : x ∈ Icc a b) :
    ∃ v ∈ Icc (0:ℝ) 1, blend v a b = x := by
  rcases hx.1.eq_or_lt with h|h
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [blend,h]⟩
  have hb := sub_pos.mpr (h.trans_le hx.2)
  exact ⟨(x-a)/(b-a),⟨div_nonneg (by linarith) hb.le,(div_le_one hb).mpr
    (by linarith [hx.2])⟩,by unfold blend; field_simp; ring⟩

lemma Deg.mix {f g : ℝ → ℝ} (hf : Deg 1 f) (hg : Deg 1 g) (v) :
    Deg 1 (fun t => blend v (f t) (g t)) := (hf.scale _).add (hg.scale _)

namespace Row
namespace Law
variable (p : Law)

def parent (s z : ℝ) := (p.M 0+p.slope*(p.A 0-s)-z)/p.η

lemma parent_eq (h : 0 < p.η) (x u) :
    p.parent (p.A x+u) (p.M x-p.slope*u) = x := by
  unfold parent
  rw [div_eq_iff h.ne']
  unfold M slope L b A Φ
  ring

variable {x z : ℝ → ℝ}

lemma A_deg (h : Deg 1 x) : Deg 1 (fun t => p.A (x t)) :=
  (Deg.const _).sub (h.scale _)

lemma M_deg (h : Deg 1 x) : Deg 1 (fun t => p.M (x t)) := by
  have ha := p.A_deg h
  exact ((Deg.add (Deg.const _) (ha.scale _)).sub (p.A_deg ha)).sub
    (((Deg.const _).add ((ha.add (Deg.const _)).scale _)).add (h.scale _))

lemma parent_deg (h : Deg 1 x) (k : Deg 1 z) :
    Deg 1 (fun t => p.parent (x t) (z t)) :=
  (((Deg.const _).add (((Deg.const _).sub h).scale _)).sub k).div _

end Law

namespace Rebate
variable (R : Rebate) {x z : ℝ → ℝ}

lemma poly_deg (h : Deg 1 x) (k : Deg 1 z) :
    Deg 4 (fun t => R.poly (x t) (z t)) := by
  have H := h.add (Deg.const (1/4))
  have hc := ((Deg.const R.c).add (H.scale R.g)).add (k.times R.d)
  have hb := ((Deg.const R.b).add (H.scale R.f)).next.add (k.mul hc)
  have ha := ((Deg.const R.a).add (H.scale R.e)).next.next.add (k.mul hb)
  exact (Deg.const _).add (k.mul ha)

lemma primitive_deg (h : Deg 1 x) (k : Deg 1 z) :
    Deg 5 (fun t => R.primitive (x t) (z t)) := by
  have H := h.add (Deg.const (1/4))
  have hc := (((Deg.const R.c).add (H.scale R.g)).div 4).add (k.times (R.d/5))
  have hb := (((Deg.const R.b).add (H.scale R.f)).div 3).next.add (k.mul hc)
  have ha := (((Deg.const R.a).add (H.scale R.e)).div 2).next.next.add (k.mul hb)
  exact k.mul ((Deg.const _).add (k.mul ha))

def limit (p : Law) (s : ℝ) := (p.M s-R.finish s)/p.slope

lemma limit_deg (p : Law) (h : Deg 1 x) : Deg 1 (fun t => R.limit p (x t)) :=
  ((p.M_deg h).sub ((Deg.const _).add (h.scale _))).div _

def raw (p : Law) (s z : ℝ) :=
  (R.primitive s (p.M s)-R.primitive s (p.M s-p.slope*z))/p.slope

lemma raw_deg (p : Law) (h : Deg 1 x) (k : Deg 1 z) :
    Deg 5 (fun t => R.raw p (x t) (z t)) :=
  ((R.primitive_deg h (p.M_deg h)).sub
    (R.primitive_deg h ((p.M_deg h).sub (k.scale _)))).div _

def balance (p : Law) (Q : Approximation) (c s z l : ℝ) :=
  Q.val (p.A s+z)-Q.val (p.A s)-2*Q.δ.real -
    c*R.poly (p.parent s z) z - R.raw p s l

lemma balance_deg (p : Law) (Q : Approximation) (c) {l : ℝ → ℝ}
    (a : Deg 1 x) (b : Deg 1 z) (d : Deg 1 l) :
    Deg 5 (fun t => R.balance p Q c (x t) (z t) (l t)) :=
  ((((Q.deg ((p.A_deg a).add b)).sub (Q.deg (p.A_deg a))).sub (Deg.const _)).sub
    ((R.poly_deg (p.parent_deg a b) b).next.scale _)).sub (R.raw_deg p a d)

end Rebate
end Row
end
end Shannon
