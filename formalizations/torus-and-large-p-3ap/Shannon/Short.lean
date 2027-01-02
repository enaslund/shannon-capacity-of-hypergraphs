module

public import Shannon.ShortFrame

@[expose] public section

/-! # Integration on a short row -/

namespace Shannon.Row.Bid
noncomputable section
open Set MeasureTheory Alphabet Filter Topology Shannon.Tree intervalIntegral Law

variable {p : Law} (B : Bid p)

def shortPay (x l : ℝ) :=
  ((∫ r in p.A x+l..p.b x-3*p.D, B.main r) -
    ∫ r in p.A x+min l (3*p.d)..p.A x+3*p.d, B.toll x r) +
    ∫ r in p.b x-3*p.D..p.b x, B.charged x r

variable {B} [regime : Policy] {V : Prices} {a x l : ℝ} {H F : Family}
  (m : p.Clear) (d : B.Context V H F) (h : B.Backed V F a) (ha : 0 ≤ a)
  (hx : p.short x) (hl : l ∈ Icc 0 (p.allowance x))

include m d h ha hx hl

lemma short_integral :
    a*B.shortPay x l ≤ (stream V H F hx l).pay (p.A x+l) (p.b x) := by
  let y := p.A x+l
  let q := p.A x+3*p.d
  let g := p.b x-3*p.D
  let u := max y q
  let P := stream V H F hx l
  have hb : y ≤ g := by
    have hu := hl.2
    unfold allowance Law.L at hu
    unfold y g
    linarith
  have hg : u ≤ g := max_le hb (m.split hx)
  have hk : g ≤ p.b x := by unfold g; linarith [p.Dpos]
  have he : a*((∫ r in y..u, B.main r) -
      ∫ r in p.A x+min l (3*p.d)..q, B.toll x r) ≤ P.pay y u := by
    rcases le_total l (3*p.d) with ho|ho
    · have hu : u = q := max_eq_right (by unfold y q; linarith)
      rw [hu,min_eq_left ho]
      have hi := (B.mc.intervalIntegrable y q (μ := volume)).sub
        ((B.cont_toll x).intervalIntegrable y q)
      have hw := P.bound (le_trans (le_max_left _ _) hu.le) (hi.const_mul a)
        (fun r hr => first_part m d h ha hx hl.1 hr)
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (B.mc.intervalIntegrable _ _)
        ((B.cont_toll x).intervalIntegrable _ _)] at hw
      exact hw
    have hu : u = y := max_eq_left (by unfold y q; linarith)
    rw [hu,min_eq_right ho]
    simp [q,Stream.pay]
  have hm : a*(∫ r in u..g, B.main r) ≤ P.pay u g := by
    rw [← intervalIntegral.integral_const_mul]
    apply P.bound hg ((B.mc.intervalIntegrable u g).const_mul a)
    intro r hr
    have hr' : r ∈ Ioo (p.A x+l) (p.b x) :=
      ⟨(le_max_left _ _).trans_lt hr.1,hr.2.trans_le hk⟩
    have hf := Law.strict_free (e := p) (x := x) (G := H) (r := r) V
      (by have := hr.2; unfold g at this; linarith)
    simpa only [one_mul] using later m d h ha hx hl.1 hr' ((le_max_right _ _).trans_lt hr.1)
      zero_le_one hf
  have ht : a*(∫ r in g..p.b x, B.charged x r) ≤ P.pay g (p.b x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply P.bound hk (((B.cont_charged _).intervalIntegrable _ _).const_mul _)
    intro r hr
    have hr' : r ∈ Ioo (p.A x+l) (p.b x) := ⟨hb.trans_lt hr.1,hr.2⟩
    rw [charged,mul_left_comm]
    exact later m d h ha hx hl.1 hr' ((m.split hx).trans_lt hr.1)
      (B.ap _) (d.paid (m.fee x hx r hr))
  unfold shortPay
  rw [← integral_add_adjacent_intervals (B.mc.intervalIntegrable _ u)
      (B.mc.intervalIntegrable u _),
    ← P.add y g (p.b x),← P.add y u g]
  unfold y q g at *
  linarith only [he,hm,ht]

lemma short_bound :
    a*B.shortPay x l ≤ B.c*quote V (p.shortened F x l) := by
  have hl' : p.A x+l ≤ p.b x := by
    have hu := hl.2
    unfold allowance Law.L at hu
    linarith [p.Dpos]
  have hu : p.b x ≤ p.A x+l+2 := by
    have he := hx.2
    unfold L at he; linarith [hl.1]
  apply (short_integral m d h ha hx hl).trans
  apply (Frame.income_le V (S := simple hx) (x := x) (e := p)
    (K := p.portion H x l) d.aux_safe d.safe hl' hu).trans
  exact mul_le_mul d.upper (quote_mono V (sub_shortened m d hx)) (quote_bounds V _).1 B.cp.le

omit regime m d h ha hx hl in
lemma short_removed (B : Bid p) (x l) :
    B.shortPay x 0 - B.shortPay x l = (∫ r in p.A x..p.A x+l, B.main r) -
      ∫ r in p.A x..p.A x+min l (3*p.d), B.toll x r := by
  unfold shortPay
  rw [min_eq_left (by linarith [p.dpos] : 0 ≤ 3*p.d),add_zero]
  have hf := integral_add_adjacent_intervals (B.mc.intervalIntegrable (μ := volume)
    (p.A x) (p.A x+l)) (B.mc.intervalIntegrable _ (p.b x-3*p.D))
  have ht := integral_add_adjacent_intervals ((B.cont_toll x).intervalIntegrable (μ := volume)
    (p.A x) (p.A x+min l (3*p.d))) ((B.cont_toll x).intervalIntegrable _ (p.A x+3*p.d))
  linarith only [hf,ht]

omit m d h ha hx hl in
structure Short (B : Bid p) : Prop where
  full : ∀ x, p.short x → B.c*(B.request x+B.ε) ≤ B.shortPay x 0
  refund : ∀ x, p.short x → ∀ l ∈ Icc 0 (p.allowance x),
    B.shortPay x 0-B.shortPay x l ≤ B.c*B.debit x l

lemma Short.improve (s : B.Short) :
    a*(B.cost x l+B.ε) ≤ quote V (p.shortened F x l) := by
  have hi : B.c * (B.cost x l+B.ε) ≤ B.shortPay x l := by
    unfold cost
    linarith only [s.full _ hx,s.refund x hx _ hl]
  apply le_of_mul_le_mul_left _ B.cp
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hi ha).trans (short_bound m d h ha hx hl)

omit hx hl in
lemma Short.combine (s : B.Short)
    (long : ∀ y, -0.5 < y → 1 < p.L y → a*(B.request y+B.ε) ≤ quote V (F y)) :
    B.Improvement V F a := by
  refine ⟨?_,fun y hy l hl => s.improve m d h ha hy ⟨hl.1,hl.2.le⟩⟩
  intro y hy
  rcases le_or_gt (p.L y) 1 with hu|hu
  · have hj : p.short y := ⟨hy,hu⟩
    have hz : 0 ∈ Icc 0 (p.allowance y) :=
      ⟨le_rfl,by unfold allowance; linarith [m.gap y hj,p.dpos]⟩
    have hh := s.improve m d h ha hj hz
    rw [cost,B.base,sub_zero] at hh
    exact hh.trans (quote_mono V inter_subset_left)
  exact long _ hy hu

end
end Shannon.Row.Bid
