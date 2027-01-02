module

public import Shannon.ShortChord

@[expose] public section

/-! # The short-row certificate -/

namespace Shannon.Row
open Set

namespace Settings
local macro "suitable" : tactic =>
  `(tactic| (constructor <;> intros <;> norm_num [Law.b,Law.β,Law.A,Params.Proper.law,
    first,second,primary,secondary,make,Rebate.inputs] at * <;> grind))

theorem first_suitable : first_proper.law.Suitable := by suitable
theorem second_suitable : second_proper.law.Suitable := by suitable
theorem secondary_suitable : secondary_proper.law.Suitable := by suitable
end Settings

namespace Book
open Exact
variable (B : Book)

def bill (x : Exact) :=
  let p := B.p
  let a := p.A x
  let b := a+3*p.d
  B.R.payment p B.T a b (p.Φ x a) (p.Φ x b)

def shortPay (x : Exact) (n : ℕ) :=
  let p := B.p
  B.T.firstAt (p.b x-3*p.D) - B.T.firstAt (p.A x) - 3*p.d*B.bill x + B.feePay x n

def safety :=
  let p := B.p
  let u := 4*natural B.T.n^2
  let v := 4*natural B.G.n^2
  let w := 3*p.D*B.γ
  (65/100*p.B^2+3*p.d*(26/100*p.g^2) +
    w*((B.K+845/1000)*p.B^2 + (B.L+845/1000)*p.κ^2))/u + w*(B.K/u+B.L/v)

def node (i : ℕ) := rat i B.T.n B.T.pos-1/2

def shortCheck (n i : ℕ) :=
  Exact.le (B.p.c*(billionths (B.T.w i)+B.δ)+B.safety) (B.shortPay (B.node i) n)

def shortScan (n k : ℕ) :=
  decide (0 < n ∧ 2*k ≤ B.T.n) && Exact.lt 1 (B.p.L (B.node k)) &&
    scan (B.shortCheck n) (k+1)

namespace Sound
noncomputable section
variable {B} (h : B.Sound) (e : Raise)

lemma bill (m : h.law.Suitable) {r : Exact} (hr : r.real ∈ Icc (-0.5:ℝ) 0) :
    (B.bill r).real = mean ((h.pattern e).front r.real) := by
  have hx := m.left _ hr
  rw [Book.bill,Formula.real_payment _ _ _ _ _ h.params h.table.toValid]
  have ha : (B.p.A r).real = h.law.A r.real := by simp [law,Params.Proper.law,Law.A]
  have hb : (B.p.A r+3*B.p.d).real = h.law.A r.real+3*h.law.d := by
    rw [Exact.real_add,ha,Exact.real_mul]; simp [law,Params.Proper.law]
  have hf (x) : (B.p.Φ r x).real = h.law.Φ r.real x.real := by
    simp [law,Params.Proper.law,Law.Φ,Law.C]
  rw [hf,hf,ha,hb,← h.smooth.toSmooth.integral_eq _ _ hx.1 hx.2]
  apply mean.congr
  intro t _
  have hs := h.law.mix_Φ t r.real r.real (h.law.A r.real) (h.law.A r.real+3*h.law.d)
  rw [blend_same] at hs
  rw [← hs,show blend t (h.law.A r.real) (h.law.A r.real+3*h.law.d) =
      h.law.A r.real+3*h.law.d*t by unfold blend; ring]
  rfl

lemma safety : B.safety.real = h.err := by
  norm_num [Book.safety,err,coeff,Spline.tolerance,Table.spline,law,Params.Proper.law]

lemma shortPay (m : h.law.Suitable) {r : Exact} (hr : r.real ∈ Icc (-0.5:ℝ) 0)
    {n} (hn : 0 < n) :
    (B.shortPay r n).real ≤ (h.pattern e).rowPay r.real := by
  rw [Book.shortPay,Exact.real_add,Exact.real_sub,Exact.real_sub,Exact.real_mul,
    h.table.toValid.firstAt,h.table.toValid.firstAt,h.bill e m hr,Pattern.row_eq]
  refine add_le_add (le_of_eq ?_) (h.feePay e m hr.1 hn)
  simp [Law.b,Law.β,Law.A,law,Params.Proper.law,pattern]

lemma real_node (B : Book) (i) : (B.node i).real = knot B.T.spline.n i := by
  simp [node,knot,Table.spline]

lemma shortCheck (m : h.law.Suitable) {n i} (hn : 0 < n) (hi : 2*i ≤ B.T.n)
    (hc : B.shortCheck n i = true) :
    B.p.c.real*(B.T.spline.v i+B.δ.real)+h.err ≤ (h.pattern e).rowPay (knot B.T.spline.n i) := by
  have hk : (B.node i).real ∈ Icc (-0.5:ℝ) 0 := by
    rw [real_node,knot]
    have hu : (2:ℝ)*i ≤ B.T.spline.n := by exact_mod_cast hi
    have hv : 0 ≤ (i:ℝ)/B.T.spline.n := by positivity
    have ht := (div_le_iff₀ B.T.spline.positive).mpr (show (i:ℝ) ≤ 1/2*B.T.spline.n by linarith)
    constructor <;> linarith
  simp only [Book.shortCheck,Exact.le_iff,Exact.real_add,Exact.real_mul,
    real_billionths,h.safety] at hc
  rw [← real_node]
  exact hc.trans (h.shortPay e m hk hn)

theorem shortFull (m : h.law.Suitable) {n k} (hc : B.shortScan n k = true)
    {x} (hx : h.law.short x) :
    B.p.c.real*(B.T.spline.val x+B.δ.real) ≤ (h.pattern e).rowPay x := by
  simp only [shortScan,Bool.and_eq_true,decide_eq_true_eq,Exact.lt_iff,scan_iff] at hc
  obtain ⟨⟨⟨hn,hk⟩,hl⟩,hs⟩ := hc
  have hu : 1 < h.law.L (knot B.T.spline.n k) := by
    rw [← real_node]
    simpa [Law.L,Law.A,Law.b,Law.β,law,Params.Proper.law] using hl
  have hu' := m.increasing.lt_iff_lt.mp (hx.2.trans_lt hu)
  have hw : knot B.T.spline.n k ≤ 0 := by
    have hb : (2:ℝ)*k ≤ B.T.spline.n := by exact_mod_cast hk
    unfold knot
    exact sub_nonpos.mpr ((div_le_iff₀ B.T.spline.positive).mpr (by linarith))
  obtain ⟨i,hi,t,ht,hx'⟩ := B.T.spline.segment ⟨hx.1.le,by linarith⟩
  have hi' : i < k := by
    have ha := B.T.spline.index_mono hu'
    rw [hx',Spline.idx_knot,Spline.idx_part] at ha
    exact_mod_cast (lt_of_le_of_lt (le_add_of_nonneg_right ht.1) ha)
  have hmem (j : ℕ) (hj : j ≤ k) : knot B.T.spline.n j ∈ Icc (-0.5:ℝ) 0 := by
    refine ⟨?_,le_trans (B.T.spline.index_mono.le_iff_le.mp ?_) hw⟩
    · unfold knot; linarith [show 0 ≤ (j:ℝ)/B.T.spline.n by positivity]
    rw [Spline.idx_knot,Spline.idx_knot]; exact_mod_cast hj
  have he := blend_le ht (h.shortCheck e m hn (show 2*i ≤ B.T.n by omega) (hs i (by omega)))
    (h.shortCheck e m hn (show 2*(i+1) ≤ B.T.n by omega) (hs _ (by omega)))
  have hh := h.row_chord e m ht (hmem i hi'.le) (hmem (i+1) hi') (by unfold knot; push_cast; ring)
  rw [hx',Spline.piece _ hi ht]
  rw [blend_add,blend_mul,blend_add,blend_same,blend_same] at he
  exact le_of_add_le_add_right (he.trans hh)

theorem short (m : h.law.Suitable) {n k} (hc : B.shortScan n k = true)
    (hh : ∀ x, h.law.short x → B.p.c.real*e.fn x ≤ B.p.t.real*(h.pattern e).paid x) :
    (h.pattern e).Short :=
  ⟨fun _ => h.shortFull e m hc,hh,fun _ hx _ hl =>
    Rebate.refund h.clear h.valid rfl hx hl.1⟩

end
end Sound
end Book
end Shannon.Row
