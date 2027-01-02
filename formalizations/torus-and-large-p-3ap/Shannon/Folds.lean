module

public import Shannon.ChargePoly

@[expose] public section

/-!
# The two polynomial pieces

Write s for the next input and z for the unused width there.
These determine the original input. Below the stopping line the
whole interval contributes to the credit. Above it we evaluate
the same polynomial only up to that line.
-/

namespace Shannon.Row
open Set Exact

structure Window where
  a : Exact
  b : Exact
  lo : Exact
  hi : Exact

namespace Window
variable (W : Window) (p : Params) (R : Formula) (Q : Approximation) (i : Bool)

def parent (s z : Exact) := (p.M 0+p.slope*(p.A 0-s)-z)/p.η

def test (x y : Exact) :=
  let s := mix x W.a W.b
  let u := R.limit p s
  let z := if i then mix y u W.hi else mix y W.lo u
  let l := if i then u else z
  Q.sample (p.A s+z)-Q.sample (p.A s)-2*Q.δ-
    p.c*R.poly (parent p s z) z -
    (R.primitive s (p.M s)-R.primitive s (p.M s-p.slope*l))/p.slope

def small (x y : Exact) :=
  let s := mix x W.a W.b
  let z := mix y W.lo W.hi
  17/100-R.poly (parent p s z) z

def check :=
  Bernstein.check (W.small p R) && Bernstein.check (W.test p R Q false) &&
    Bernstein.check (W.test p R Q true)

noncomputable section

def S (x : ℝ) := blend x W.a.real W.b.real

variable {p} (h : p.Proper)
def Z (x y : ℝ) :=
  let u := R.real.limit h.law (W.S x)
  if i then blend y u W.hi.real else blend y W.lo.real u

def error (x y : ℝ) :=
  let s := W.S x
  let z := W.Z R i h x y
  R.real.balance h.law Q p.c.real s z (if i then R.real.limit h.law s else z)

lemma point (x y) : (W.test p R Q i x y).real = W.error R Q i h x.real y.real := by
  cases i <;>
    simp only [test,error,Z,S,Bool.false_eq_true,ite_false,ite_true,Exact.real_sub,Exact.real_div,
      Exact.real_mul,Exact.real_add,real_mix,Approximation.real_sample,Formula.real_poly,
      Formula.real_primitive,Formula.real_limit _ _ h,parent] <;>
    simp [Rebate.balance,Rebate.raw,Rebate.limit,Law.parent,Params.Proper.law,
      Law.M,Law.L,Law.A,Law.b,Law.β,Law.Φ,Law.C,Law.slope]

lemma piece (hc : Bernstein.check (W.test p R Q i) = true)
    {x y} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ W.error R Q i h x y := by
  have hs : Deg 1 W.S := Deg.segment _ _
  have hu := R.real.limit_deg h.law hs
  apply Bernstein.square hc _ _ (W.point R Q i h) hx hy
  · intro v
    cases i
    · exact R.real.balance_deg _ _ _ hs ((Deg.const _).mix hu _) ((Deg.const _).mix hu _)
    exact R.real.balance_deg _ _ _ hs (hu.mix (Deg.const _) _) hu
  intro v
  cases i
  · exact R.real.balance_deg _ _ _ (Deg.const _) (Deg.segment _ _) (Deg.segment _ _)
  exact R.real.balance_deg _ _ _ (Deg.const _) (Deg.segment _ _) (Deg.const _)

structure Conditions : Prop where
  eta : 0 < p.η.real
  pos : 0 ≤ W.lo.real
  middle : ∀ s ∈ Icc W.a.real W.b.real,
    R.real.limit h.law s ∈ Icc W.lo.real W.hi.real
  stop : ∀ x, h.law.short x → R.real.limit h.law x ∈ Icc 0 (3*h.law.d)
  enter : ∀ x, h.law.short x → ∀ u ∈ Ioo 0 (R.real.limit h.law x),
    h.law.A x+u ∈ Icc W.a.real W.b.real ∧
      h.law.M x-h.law.slope*u ∈ Icc W.lo.real W.hi.real
  floor : -0.4 ≤ W.a.real
  domain : ∀ s ∈ Icc W.a.real W.b.real, ∀ z ∈ Icc W.lo.real W.hi.real,
    h.law.A s ∈ Ioo (-0.4:ℝ) 0 ∧ h.law.A s+z ∈ Ioo (-0.4:ℝ) 0

variable {W R Q h s z} (m : W.Conditions R h)

theorem floor_charge (ht : Bernstein.check (W.small p R) = true)
    (hs : s ∈ Icc W.a.real W.b.real) (hz : z ∈ Icc W.lo.real W.hi.real) :
    R.real.poly (h.law.parent s z) z ≤ 17/100 := by
  obtain ⟨x,hx,rfl⟩ := segment_of_mem hs
  obtain ⟨y,hy,rfl⟩ := segment_of_mem hz
  let f (x y : ℝ) := (17:ℝ)/100-R.real.poly
    (h.law.parent (W.S x) (blend y W.lo.real W.hi.real)) (blend y W.lo.real W.hi.real)
  apply sub_nonneg.mp
  apply Bernstein.square (g := f) ht _ _ _ hx hy
  · intro y
    exact (Deg.const _).sub (R.real.poly_deg
      (h.law.parent_deg (Deg.segment _ _) (Deg.const _)) (Deg.const _)).next
  · intro x
    exact (Deg.const _).sub (R.real.poly_deg
      (h.law.parent_deg (Deg.const _) (Deg.segment _ _)) (Deg.segment _ _)).next
  intro a b
  simp [small,parent,f,S,Law.parent,Params.Proper.law,
    Law.M,Law.L,Law.A,Law.b,Law.β,Law.Φ,Law.C,Law.slope]

include m

lemma balance (hc : W.check p R Q = true)
    (hs : s ∈ Icc W.a.real W.b.real) (hz : z ∈ Icc W.lo.real W.hi.real) :
    0 ≤ R.real.balance h.law Q p.c.real s z (min z (R.real.stop h.law s)) := by
  obtain ⟨x,hx,rfl⟩ := segment_of_mem hs
  have hl := m.middle _ hs
  have he : R.real.stop h.law (W.S x) = R.real.limit h.law (W.S x) :=
    max_eq_right (m.pos.trans hl.1)
  rw [show blend x W.a.real W.b.real = W.S x from rfl,he]
  simp only [check,Bool.and_eq_true] at hc
  rcases le_total z (R.real.limit h.law (W.S x)) with h'|h'
  · obtain ⟨y,hy,rfl⟩ := segment_of_mem ⟨hz.1,h'⟩
    rw [min_eq_left h']
    exact W.piece R Q false h hc.1.2 hx hy
  obtain ⟨y,hy,rfl⟩ := segment_of_mem ⟨h',hz.2⟩
  rw [min_eq_right h']
  exact W.piece R Q true h hc.2 hx hy

theorem valid {T : Table} (ht : T.Valid)
    (hc : W.check p R Q = true) (ha : Q.check T (-2/5) 0 = true)
    (hf : Exact.le (17/100) (T.atValue (-2/5)) = true) :
    R.real.Valid h.law T.spline p.c.real := by
  have he (x) (hx : h.law.short x) :
      R.real.stop h.law x = R.real.limit h.law x := max_eq_right (m.stop _ hx).1
  have hg (x) (hx : h.law.short x) :
      R.real.stop h.law x ∈ Icc 0 (3*h.law.d) := (he x hx).symm ▸ m.stop _ hx
  have hn : 0 < h.law.η := m.eta
  refine ⟨h.cp,h.tilt',hg,?_,?_⟩
  · intro x hx u hu
    rw [he x hx] at hu
    obtain ⟨hs,hz⟩ := m.enter _ hx _ hu
    simp only [check,Bool.and_eq_true] at hc
    have h₁ := floor_charge (h := h) hc.1.1 hs hz
    rw [h.law.parent_eq hn] at h₁
    have hp : (17:ℝ)/100 ≤ T.spline.val (-0.4) := by
      rw [Exact.le_iff,Table.Valid.atValue _ ht] at hf
      norm_num at hf ⊢
      exact hf
    exact h₁.trans (hp.trans (ht.inc.mono (m.floor.trans hs.1)))
  intro x hx u hu
  rw [he x hx] at hu
  obtain ⟨hs,hz⟩ := m.enter _ hx _ hu
  have hb := balance m hc hs hz
  rw [Rebate.balance,h.law.parent_eq hn] at hb
  have hh (y) (hy : y ∈ Ioo (-0.4:ℝ) 0) :
      T.spline.integral 1 y - Q.val y ∈ Icc (-Q.δ.real) Q.δ.real :=
    Approximation.proved ht ha (by norm_num at hy ⊢; exact hy)
      ⟨by linarith [hy.1],by linarith [hy.2]⟩
  obtain ⟨h₁,h₂⟩ := m.domain _ hs _ hz
  rw [Law.lost,h.law.unused,max_eq_right (m.pos.trans hz.1),Rebate.loss,
    le_div_iff₀ h.cp,Rebate.area,Rebate.bill]
  unfold Rebate.raw at hb
  unfold Rebate.credit
  linarith only [hb,(hh _ h₁).2,(hh _ h₂).1]

end
end Window
end Shannon.Row
