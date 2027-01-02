module

public import Shannon.ProductChord

@[expose] public section

/-! # The charged end of a short interval -/

namespace Shannon.Row
open Set

namespace Law
noncomputable section
variable (p : Law)

structure Suitable : Prop where
  lo : -0.5 ≤ p.b (-0.5)-3*p.D
  fee : -0.5 ≤ p.κ*(-0.5)-p.α
  left : ∀ x ∈ Icc (-0.5:ℝ) 0, p.A x ∈ Rebate.inputs ∧ p.A x+3*p.d ∈ Rebate.inputs
  strict : 0 < p.B+p.g

def topPoint (x t) := blend t (p.b x-3*p.D) (p.b x)
def topFee (x t) := blend t (2*p.α+p.κ*x) (p.κ*x-p.α)

lemma fee_eq (x t) : p.firstFee x (p.topPoint x t) = p.topFee x t := by
  unfold firstFee fee μ topPoint topFee blend
  field_simp [p.Dpos.ne']; ring

lemma topPoint_eq (x t) : p.topPoint x t = p.b x-3*p.D*(1-t) := by
  unfold topPoint blend; ring

lemma topFee_eq (x t) : p.topFee x t = p.κ*x+(2-3*t)*p.α := by
  unfold topFee blend; ring

lemma topPoint_mono {x y} (h : x ≤ y) (t) : p.topPoint x t ≤ p.topPoint y t := by
  rw [topPoint_eq,topPoint_eq]; exact sub_le_sub (p.b_mono h) le_rfl

lemma topFee_mono {x y} (h : x ≤ y) (t) : p.topFee x t ≤ p.topFee y t := by
  rw [topFee_eq,topFee_eq]; exact add_le_add_left (mul_le_mul_of_nonneg_left h p.kpos) _

variable {p}

lemma Suitable.bounds (m : p.Suitable) {x t} (hx : -0.5 ≤ x) (ht : t ∈ Icc (0:ℝ) 1) :
    -0.5 ≤ p.topPoint x t ∧ -0.5 ≤ p.topFee x t := by
  refine ⟨le_trans ?_ (p.topPoint_mono hx t),le_trans ?_ (p.topFee_mono hx t)⟩
  · simpa [topPoint] using blend_le ht m.lo
      (show -0.5 ≤ p.b (-0.5) by linarith [m.lo,p.Dpos])
  simpa [topFee] using blend_le ht
    (show -0.5 ≤ 2*p.α+p.κ*(-0.5) by linarith [m.fee,p.apos]) m.fee

lemma Suitable.increasing (m : p.Suitable) : StrictMono p.L := by
  intro x y h
  unfold L A b
  linarith only [mul_pos m.strict (sub_pos.mpr h)]

end
end Law

namespace Book
variable (B : Book)

def feePay (x : Exact) (n : ℕ) :=
  let p := B.p
  let y := p.b x
  3*p.D*B.γ*Table.Grid.product B.T B.G B.K B.L (y-3*p.D) y (2*p.α+p.κ*x) (p.κ*x-p.α) n

namespace Sound
noncomputable section
variable {B} (h : B.Sound) (e : Raise)

def income (x t : ℝ) := B.T.spline.val (h.law.topPoint x t) *
      B.G.spline.val (h.law.topFee x t)

@[fun_prop] lemma income_cont (x) : Continuous (h.income x) := by
  unfold income Law.topPoint Law.topFee; fun_prop

lemma fee_eq (x) : (h.pattern e).paid x =
    3*h.law.D*B.γ.real * mean (h.income x) := by
  rw [Pattern.paid,← mean.change,show h.law.b x-(h.law.b x-3*h.law.D) = 3*h.law.D by ring,
    mul_assoc (3*h.law.D) B.γ.real,← mean.mul B.γ.real]
  congr 1
  apply mean.congr
  intro t _
  change (B.γ.real*B.G.spline.val (h.law.firstFee x (h.law.topPoint x t))) *
    B.T.spline.val (h.law.topPoint x t) = _
  rw [Law.fee_eq,income]; ring

lemma fee_mono : Monotone (h.pattern e).paid := by
  intro x y hh
  rw [fee_eq,fee_eq]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith [h.law.Dpos]) h.scale.1.le)
  apply mean.mono (h.income_cont _) (h.income_cont _)
  intro t _
  exact mul_le_mul (h.table.inc.mono (h.law.topPoint_mono hh _))
    (h.tests.inc.mono (h.law.topFee_mono hh _)) (h.tests.toValid.nonneg _)
      (h.table.toValid.nonneg _)

variable {x y v : ℝ}

def feeError (v x y : ℝ) :=
  ((B.K.real+0.845)*h.law.B^2 + (B.L.real+0.845)*h.law.κ^2)*spread v x y +
    B.T.spline.tolerance B.K.real + B.G.spline.tolerance B.L.real

lemma fee_chord (m : h.law.Suitable) (hv : v ∈ Icc (0:ℝ) 1)
    (hx : -0.5 ≤ x) (hy : -0.5 ≤ y) :
    blend v ((h.pattern e).paid x) ((h.pattern e).paid y) ≤
      (h.pattern e).paid (blend v x y) + 3*h.law.D*B.γ.real*h.feeError v x y := by
  simp only [fee_eq,blend_mul,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith [h.law.Dpos]) h.scale.1.le)
  apply mean.chord v (h.income_cont _) (h.income_cont _) (h.income_cont _)
  intro t ht
  have xx := m.bounds hx ht
  have yy := m.bounds hy ht
  refine (h.table.product_chord h.tests h.top.le h.max hv xx.1 yy.1 xx.2 yy.2).trans_eq ?_
  unfold income feeError
  rw [show h.law.topPoint (blend v x y) t = blend v (h.law.topPoint x t) (h.law.topPoint y t)
      by simp only [Law.topPoint_eq,Law.mix_b,blend_sub,blend_same],
    show h.law.topFee (blend v x y) t = blend v (h.law.topFee x t) (h.law.topFee y t)
      by simp only [Law.topFee_eq,blend_add,blend_mul,blend_same]]
  congr 1
  unfold spread
  simp only [Law.topPoint_eq,Law.topFee_eq,Law.b,sub_sub_sub_cancel_right,add_sub_add_right_eq_sub,
    add_sub_add_left_eq_sub]
  ring

theorem feePay (m : h.law.Suitable) {r : Exact} (hr : -0.5 ≤ r.real) {n} (hn : 0 < n) :
    (B.feePay r n).real ≤ (h.pattern e).paid r.real := by
  have hb := m.bounds hr (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  have ha := m.bounds hr (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  simp only [Law.topPoint,Law.topFee,blend_zero,blend_one] at ha hb
  rw [fee_eq]
  unfold Book.feePay
  rw [Exact.real_mul,Exact.real_mul,Exact.real_mul]
  norm_num only [Exact.real_lit,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith [h.params.Dpos]) h.scale.1.le)
  have hh := Table.Grid.bound h.table h.tests
    (x := B.p.b r-3*B.p.D) (y := B.p.b r) (a := 2*B.p.α+B.p.κ*r) (b := B.p.κ*r-B.p.α) hn
  simp only [Exact.real_add,Exact.real_mul,Exact.real_sub,Exact.real_lit,
    Params.real_b,Params.real_β] at hh
  norm_num only [Nat.cast_ofNat] at hh ha hb
  exact hh hb.1 ha.1 hb.2 ha.2

end
end Sound
end Book
end Shannon.Row
