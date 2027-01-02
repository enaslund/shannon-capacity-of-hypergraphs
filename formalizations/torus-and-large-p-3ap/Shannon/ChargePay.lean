module

public import Shannon.Net

@[expose] public section

/-! # Charged portions, with and without a width restriction -/

namespace Shannon
open Set

namespace Face
def start (x : Face) : Face := along x.a x.c
def finish (x : Face) : Face := along x.b x.d

lemma line (x : Face) (v u t) : x.start.point x.finish v u t = x.eval v t := by
  rw [point,start,finish,eval_along,eval_along]
  exact (blend_swap _ _ _ _ _ _).symm

lemma sides {x y : Face} (h : x.lt y) : x.start.lt y.start ∧ x.finish.lt y.finish := by
  simp only [start,finish,along,lt,Corners.check,Bool.and_eq_true] at h ⊢
  tauto

end Face

namespace Patch
def start (P : Patch) : Curve := ⟨P.price.left-Edge.const P.err,P.rows⟩

lemma eval_start (P : Patch) (v) : P.start.eval v = P.eval v 0 := by
  rw [start,Curve.eval,Edge.eval_sub,Edge.eval_const,eval,Face.across_eq,blend_zero]
  simp [weight]; ring

end Patch

namespace Row
variable (B : Book) (x y : Face) (n : ℕ)

def Book.together :=
  B.γ • (B.T.pairPatch B.G B.K B.L x.start x.finish y.start y.finish n).start

lemma Book.Sound.together {B : Book} (h : B.Sound) {x y n v} (hn : 0 < n)
    (hx : (Face.const (-1/2)).lt x) (hy : (Face.const (-1/2)).lt y)
    (hv : v ∈ Icc (0:ℝ) 1) :
    (B.together x y n).eval v ≤
      mean (fun u => B.T.spline.val (x.eval v u) * B.aux (y.eval v u)) := by
  have he := h.table.pair_patch h.tests h.top.le h.max hn
    (Face.sides hx).1 (Face.sides hx).2 (Face.sides hy).1 (Face.sides hy).2 hv
    (by simp : (0:ℝ) ∈ Icc (0:ℝ) 1)
  simp only [Book.together,Curve.eval_smul,Patch.eval_start,Face.line,Book.aux] at he ⊢
  simpa only [← mean.mul,mul_left_comm B.γ.real] using mul_le_mul_of_nonneg_left he h.scale.1.le

namespace Portion
variable (P : Portion)

def check_fee :=
  (Face.const (-1/2)).lt y && (if P.cut then (P.net B).check else decide (0 < n))

def paid :=
  if P.cut then (P.net B).charge B y else B.together P.x y n

def charged : Revenue := Revenue.doubled ((B.p.t • P.paid B y n).byLength (P.r-P.l))

noncomputable section
variable {P B y n} {v : ℝ}

lemma paid_le (h : B.Sound) (b : P.check) (c : P.check_fee B y n)
    (hv : v ∈ Icc (0:ℝ) 1) :
    (P.paid B y n).eval v ≤
      mean (fun u => P.value h v u * B.aux (y.eval v u)) := by
  simp only [check_fee,Bool.and_eq_true] at c
  unfold paid
  split
  · rename_i hc
    rw [ite_eq_left hc] at c
    refine (Patch.bill h c.2 c.1 hv).trans (mean.mono ?_ ?_ ?_)
    · unfold Book.aux; fun_prop
    · unfold Book.aux; fun_prop
    intro u hu
    exact mul_le_mul_of_nonneg_right (net_bound h b hc hv hu) (h.aux_bounds _).1
  rename_i hc
  simp only [hc,Bool.false_eq_true,ite_false,decide_eq_true_eq] at c
  simp only [value,tax,hc,Bool.false_eq_true,ite_false,sub_zero]
  simp only [check,Bool.and_eq_true] at b
  exact h.together c.2 b.1.2 c.1 hv

variable [regime : Policy] {A : Register} (D : Stage A)

lemma charged_bound (b : P.check) (c : P.check_fee A.toBook y n)
    (hv : v ∈ Icc (0:ℝ) 1) (G : Stream)
    (k : ∀ u ∈ Ioo (0:ℝ) 1, P.l.eval v < P.r.eval v →
      D.s*A.aux (y.eval v u)*(D.a*(D.s*A.p.t.real*P.value D.ok.toSound v u)) ≤
        G (P.x.eval v u)) :
    D.a*(P.charged A.toBook y n).eval v D.s ≤ G.pay (P.l.eval v) (P.r.eval v) := by
  have he := mul_le_mul_of_nonneg_left (paid_le D.ok.toSound b c hv) D.ok.params.tp.1.le
  rw [← Curve.eval_smul,← mean.mul] at he
  refine G.doubled D.ha.1.le D.hs.1 hv (ordered b hv) ?_ ?_ he
  · unfold Book.aux; fun_prop
  intro u hu hr
  exact le_trans (le_of_eq (by ring)) (k u hu hr)

end
end Portion
end Row
end Shannon
