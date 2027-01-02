module

public import Shannon.Settings
public import Shannon.ProductGrid

@[expose] public section

/-!
# Data common to all the rows of a comparison

T is the trial price, G supplies the attached tests. Both are
normalized before multiplying by their respective scales.
-/

namespace Shannon
open Set

namespace Table
lemma floor (T : Table) : 0 ≤ T.spline.v 0 := by
  change 0 ≤ num (T.w 0); unfold num; positivity

lemma Valid.nonneg {T : Table} (h : T.Valid) (x) : 0 ≤ T.spline.val x :=
  T.floor.trans (h.inc.bounds x).1

lemma smooth {T : Table} (h : T.Valid) {k : ℕ} (hc : T.control 1300 k = true) :
    T.Smooth (Exact.natural k / 1000) := by
  have hh := h.controlled hc
  refine ⟨h,by norm_num at hh ⊢; exact hh.1,?_,?_⟩
  · simpa using hh.2
  simp; positivity

end Table

namespace Row
open Filter Topology

structure Book where
  p : Params
  R : Formula
  T : Table
  G : Table
  γ : Exact
  K : Exact
  L : Exact
  δ : Exact

namespace Book
variable (B : Book)

noncomputable def aux (x : ℝ) := B.γ.real*B.G.spline.val x

structure Sound : Prop where
  params : B.p.Proper
  table : B.T.Smooth B.K
  tests : B.G.Smooth B.L
  top : B.T.spline.v B.T.spline.n = 1
  max : B.G.spline.v B.G.spline.n ≤ 1
  active : 0 < B.aux (-0.4)
  scale : B.γ.real ∈ Ioc (0:ℝ) 1
  pos : 0 < B.δ.real
  clear : params.law.Clear
  valid : B.R.real.Valid params.law B.T.spline B.p.c.real
  smooth : B.R.real.Control params.law B.T.spline B.p.c.real

structure Raise where
  fn : ℝ → ℝ
  small : ∀ x, fn x ∈ Icc (0:ℝ) 1
  stays : ∀ x, ∀ᶠ y in 𝓝[<] x, fn x ≤ fn y

noncomputable section
namespace Sound
variable {B} (h : B.Sound)

abbrev law := h.params.law

include h in
lemma aux_bounds (x) : B.aux x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg h.scale.1.le (h.tests.toValid.nonneg _),
    (mul_le_of_le_one_left (h.tests.toValid.nonneg _) h.scale.2).trans
      ((h.tests.inc.bounds x).2.trans h.max)⟩

def pattern (e : Raise) : Pattern h.law where
  c := B.p.c.real
  t := B.p.t.real
  δ := B.δ.real
  f := B.T.spline
  g := B.aux
  gain := e.fn
  loss := B.R.real.loss h.law B.T.spline B.p.c.real
  cp := h.params.cp
  size := h.params.tp
  dp := h.pos
  floor := B.T.floor
  ceil := h.top
  inc := h.table.inc
  cont := continuous_const.mul B.G.spline.continuous
  gp x := (h.aux_bounds x).1
  active := h.active
  small := e.small
  stays := e.stays
  smooth := B.R.real.cont_loss _ _ _
  zero := B.R.real.zero _ _ _
  nonneg _ hx _ hl := Rebate.nonnegative h.valid h.table.toValid.nonneg hx hl.1

end Sound
end
end Book
end Row
end Shannon
