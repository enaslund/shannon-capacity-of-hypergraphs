module

public import Shannon.Ascent

@[expose] public section

/-!
# Prices as a function of the scale

The same row can be used over a range of scales s ≥ 1. The main
and auxiliary payments are linear in s. A separate increment, zero
at the initial scale, is financed by products of two payments.
-/

namespace Shannon.Row
noncomputable section
open Set MeasureTheory Alphabet Filter Topology Shannon.Tree Law

structure Pattern (p : Law) where
  c : ℝ
  t : ℝ
  δ : ℝ
  f : Spline
  g : ℝ → ℝ
  gain : ℝ → ℝ
  loss : ℝ → ℝ → ℝ
  cp : 0 < c
  size : t ∈ Ioc (0:ℝ) 1
  dp : 0 < δ
  floor : 0 ≤ f.v 0
  ceil : f.v f.n = 1
  inc : f.Increasing
  cont : Continuous g
  gp : ∀ x, 0 ≤ g x
  active : 0 < g (-0.4)
  small : ∀ x, gain x ∈ Icc (0:ℝ) 1
  stays : ∀ x, ∀ᶠ y in 𝓝[<] x, gain x ≤ gain y
  smooth : Continuous (Function.uncurry loss)
  zero : ∀ x, loss x 0 = 0
  nonneg : ∀ x, p.short x → ∀ l ∈ Ico 0 (p.allowance x), 0 ≤ loss x l

namespace Pattern
variable {p : Law} (P : Pattern p)

lemma val (x) : P.f.val x ∈ Icc (0:ℝ) 1 :=
  ⟨P.floor.trans (P.inc.bounds x).1,(P.inc.bounds x).2.trans_eq P.ceil⟩

lemma positive {s : ℝ} (hs : 1 ≤ s) : 0 < s*P.t :=
  mul_pos (zero_lt_one.trans_le hs) P.size.1

def bid {s : ℝ} (hs : 1 ≤ s) : Bid p where
  c := P.c
  ε := P.t*P.δ
  main x := s*P.t*P.f.val x
  extra x := (s-1)*P.gain x
  aux x := s*P.g x
  debit x l := s*P.t*P.loss x l
  cp := P.cp
  ep := mul_pos P.size.1 P.dp
  mc := continuous_const.mul P.f.continuous
  ac := continuous_const.mul P.cont
  dc := continuous_const.mul P.smooth
  mp x := mul_nonneg (P.positive hs).le (P.val x).1
  xp x := mul_nonneg (sub_nonneg.mpr hs) (P.small x).1
  ap x := mul_nonneg (zero_le_one.trans hs) (P.gp x)
  persists x := (P.stays x).mono fun _ h => mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs)
  base x := by rw [P.zero,mul_zero]

variable {s : ℝ}

theorem bounded (hs : s ∈ Icc (1:ℝ) (1/P.t)) : (P.bid hs.1).Bounded s := by
  have ht := (le_div_iff₀ P.size.1).mp hs.2
  have hu (x) : (P.bid hs.1).request x ≤ s := by
    have ha := mul_le_mul_of_nonneg_left (P.val x).2 (P.positive hs.1).le
    have hb := mul_le_mul_of_nonneg_left (P.small x).2 (sub_nonneg.mpr hs.1)
    simp only [Bid.request,bid]
    linarith
  refine ⟨zero_lt_one.trans_le hs.1,fun x _ => hu x,fun x hx l hl => ?_⟩
  exact (sub_le_self _ (mul_nonneg (P.positive hs.1).le (P.nonneg x hx l hl))).trans (hu _)

def tax (x r : ℝ) := P.loss r (p.lost r (p.Φ x r))
def upper (x r : ℝ) := P.g (p.firstFee x r) * P.f.val r

@[fun_prop] lemma tax_cont (x) : Continuous (P.tax x) :=
  P.smooth.comp (continuous_id.prodMk (p.cont_lost x))

def paid (x : ℝ) := ∫ r in p.b x-3*p.D..p.b x, P.upper x r

def rowPay (x : ℝ) :=
  ((∫ r in p.A x..p.b x-3*p.D, P.f.val r) -
    ∫ r in p.A x..p.A x+3*p.d, P.tax x r) + P.paid x

def removed (x l : ℝ) := (∫ r in p.A x..p.A x+l, P.f.val r) -
    ∫ r in p.A x..p.A x+min l (3*p.d), P.tax x r

structure Short : Prop where
  full : ∀ x, p.short x → P.c*(P.f.val x + P.δ) ≤ P.rowPay x
  extra : ∀ x, p.short x → P.c*P.gain x ≤ P.t*P.paid x
  refund : ∀ x, p.short x → ∀ l ∈ Icc 0 (p.allowance x), P.removed x l ≤ P.c*P.loss x l

lemma shortPay (hs : 1 ≤ s) (x : ℝ) :
    (P.bid hs).shortPay x 0 = s*P.t*(P.rowPay x + (s-1)*P.paid x) := by
  have he (r) : (P.bid hs).charged x r = s*(s*P.t)*P.upper x r := by
    simp only [Bid.charged,bid,upper]; ring
  rw [Bid.shortPay,min_eq_left (show 0 ≤ 3*p.d by linarith [p.dpos]),add_zero]
  simp_rw [he]
  change ((∫ r in p.A x..p.b x-3*p.D, s*P.t*P.f.val r) -
    ∫ r in p.A x..p.A x+3*p.d, s*P.t*P.tax x r) + _ = _
  simp only [intervalIntegral.integral_const_mul,rowPay,paid]; ring

lemma shortDiff (hs : 1 ≤ s) (x l) :
    (P.bid hs).shortPay x 0-(P.bid hs).shortPay x l = s*P.t*P.removed x l := by
  rw [Bid.short_removed]
  change (∫ r in p.A x..p.A x+l, s*P.t*P.f.val r) -
    (∫ r in p.A x..p.A x+min l (3*p.d), s*P.t*P.tax x r) = _
  rw [removed,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,mul_sub]

variable {P}
lemma Short.lift (h : P.Short) (hs : 1 ≤ s) : (P.bid hs).Short := by
  constructor
  · intro x hx
    rw [P.shortPay]
    have hb := mul_le_mul_of_nonneg_left (h.full x hx) (P.positive hs).le
    have ht := mul_nonneg (sub_nonneg.mpr hs) (P.small x).1
    have ha := le_trans (mul_le_mul_of_nonneg_left (h.extra x hx) (sub_nonneg.mpr hs))
      (le_mul_of_one_le_left (show 0 ≤ (s-1)*(P.t*P.paid x) from
        mul_nonneg (sub_nonneg.mpr hs) ((mul_nonneg P.cp.le (P.small x).1).trans
          (h.extra x hx))) hs)
    simp only [Bid.request,bid]
    linarith only [hb,ha,mul_nonneg (sub_nonneg.mpr hs)
      (mul_nonneg P.cp.le (mul_nonneg P.size.1.le P.dp.le))]
  intro x hx l hl
  rw [P.shortDiff]
  change _ ≤ P.c*(s*P.t*P.loss x l)
  rw [mul_left_comm P.c]
  exact mul_le_mul_of_nonneg_left (h.refund _ hx _ hl) (P.positive hs).le

end Pattern
end
end Shannon.Row
