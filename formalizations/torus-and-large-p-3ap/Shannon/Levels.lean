module

public import Shannon.Tracks

@[expose] public section

/-! # Verifying the three possible height functions of a column -/

namespace Shannon.Row
open Set Filter Topology

structure Levels where
  base : Face
  slope : Face
  roof : Face

namespace Levels
variable (L : Levels) (z : Face)

def above := L.base.le z && L.slope.le z && L.roof.le z
def below := z.le L.base || z.le L.slope || z.le L.roof

noncomputable def height (v u : ℝ) :=
  max (L.base.eval v u) (max (L.slope.eval v u) (L.roof.eval v u))

variable {L z} {v u : ℝ}

lemma upper (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (h : L.above z) :
    L.height v u ≤ z.eval v u := by
  simp only [above,Bool.and_eq_true] at h
  exact max_le (Face.mono hv hu h.1.1) (max_le (Face.mono hv hu h.1.2) (Face.mono hv hu h.2))

lemma lower (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (h : L.below z) :
    z.eval v u ≤ L.height v u := by
  simp only [below,Bool.or_eq_true] at h
  rcases h with (a|a)|a
  · exact le_max_of_le_left (Face.mono hv hu a)
  · exact le_max_of_le_right (le_max_of_le_left (Face.mono hv hu a))
  exact le_max_of_le_right (le_max_of_le_right (Face.mono hv hu a))

end Levels

namespace Ramp
variable (R : Ramp) (p : Params) (l r z : Edge)

def levels : Levels :=
  let w := l.tile r
  let a := R.a.tile R.a
  let d := Face.const (p.β+1/3+p.d)+(p.B+p.g) • (a+w)
  let e := R.φ.tile R.φ+p.K • w
  let f := R.c.tile R.c+R.m • w
  ⟨2-(2:Exact) • d,2-(2:Exact) • e,2-(2:Exact) • f⟩

def span (x : Face) :=
  let L := R.levels p l r
  (r.le ((2:Exact) • R.ν) && L.above (x-Face.const (3/10))) ||
  (((2:Exact) • R.ν).le l &&
    ((r.le ((2:Exact) • R.J-3) && L.above x) ||
      (((2:Exact) • R.J-3).le l && L.slope.le x)))

noncomputable section
variable {p} (h : p.Proper) (v u : ℝ)

lemma level_slope :
    (R.levels p l r).slope.eval v u =
      2-2*(R.atRow v).envelope h.law ((l.tile r).eval v u) := by
  simp [levels,atRow,Shape.envelope,Params.Proper.law]

lemma level_eq :
    (R.levels p l r).height v u =
      2-2*(R.atRow v).V h.law R.m.real ((l.tile r).eval v u) := by
  have eq (a b : ℝ) : 2-2*min a b = max (2-2*a) (2-2*b) := by
    rcases le_total a b with e|e
    · rw [min_eq_left e,max_eq_left (by linarith)]
    rw [min_eq_right e,max_eq_right (by linarith)]
  rw [Levels.height,level_slope _ _ _ h,Shape.V,eq,eq]
  congr 1
  · simp [levels,atRow,Law.L,Law.b,Law.A,Law.β,Params.Proper.law]
    ring
  simp [levels,atRow,Shape.line]

variable {R l r v u}

lemma cover {x : Face} (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (hr : l.eval v < r.eval v) (a : R.span p l r x) :
    let w := (l.tile r).eval v u
    let S := R.atRow v
    2-2*(h.law.C-S.ask h.law R.m.real w) ≤ x.eval v u ∧
      ContinuousAt (S.ask h.law R.m.real) w := by
  let w := (l.tile r).eval v u
  let S := R.atRow v
  have hw : w ∈ Ioo (l.eval v) (r.eval v) := by
    simpa [w] using blend_open hu hr
  have hk := Ioo_subset_Icc_self hu
  have c₁ : Continuous (fun q => h.law.C-S.V h.law R.m.real q+0.15) := by fun_prop
  have c₂ : Continuous (fun q => h.law.C-S.V h.law R.m.real q) := by fun_prop
  have c₃ : Continuous (fun q => h.law.C-S.envelope h.law q) := by fun_prop
  simp only [span,Bool.or_eq_true,Bool.and_eq_true] at a
  change 2-2*(h.law.C-S.ask h.law R.m.real w) ≤ _ ∧ ContinuousAt _ w
  rcases a with ⟨a,b⟩ | ⟨a,hb⟩
  · have ha : w < 2*S.ν := by simpa [S,atRow] using hw.2.trans_le (Edge.mono hv a)
    have he := Levels.upper hv hk b
    rw [level_eq _ _ _ h,Face.eval_sub,Face.eval_const] at he
    rw [show (3/10:Exact).real = 0.3 by norm_num] at he
    change 2-2*S.V h.law R.m.real w ≤ _ at he
    constructor
    · rw [Shape.ask,ite_eq_left ha]; linarith
    apply (c₁.continuousAt (x := w)).congr
    filter_upwards [gt_mem_nhds ha] with q hq
    exact (ite_eq_left hq).symm
  have ha : 2*S.ν < w := by simpa [S,atRow] using (Edge.mono hv a).trans_lt hw.1
  rcases hb with ⟨b,c⟩|⟨b,c⟩
  · have hb := hw.2.trans_le (Edge.mono hv b)
    have ht : w < 2*(S.J-1.5) := by
      norm_num [S,atRow] at hb ⊢; linarith
    have he := Levels.upper hv hk c
    rw [level_eq _ _ _ h] at he
    change 2-2*S.V h.law R.m.real w ≤ _ at he
    constructor
    · rw [Shape.ask,ite_eq_right ha.not_gt,ite_eq_left ht]; linarith
    apply (c₂.continuousAt (x := w)).congr
    filter_upwards [lt_mem_nhds ha,gt_mem_nhds ht] with q hq hq'
    rw [Shape.ask,ite_eq_right hq.not_gt,ite_eq_left hq']
  have hb := (Edge.mono hv b).trans_lt hw.1
  have ht : 2*(S.J-1.5) < w := by norm_num [S,atRow] at hb ⊢; linarith
  have he := Face.mono hv hk c
  rw [level_slope _ _ _ h] at he
  change 2-2*S.envelope h.law w ≤ _ at he
  constructor
  · rw [Shape.ask,ite_eq_right ha.not_gt,ite_eq_right ht.not_gt]; linarith
  apply (c₃.continuousAt (x := w)).congr
  filter_upwards [lt_mem_nhds ha,lt_mem_nhds ht] with q hq hq'
  rw [Shape.ask,ite_eq_right hq.not_gt,ite_eq_right hq'.not_gt]

end
end Ramp
end Shannon.Row
