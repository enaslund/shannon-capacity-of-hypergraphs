module

public import Shannon.Undivided

@[expose] public section

/-! # Width checks on the two undivided intervals -/

namespace Shannon.Row
open Set Alphabet

def invFlip (q : Edge) : Edge := 1-(1/2:Exact) • q
def reflect (r : Edge) : Edge := 2-(2:Exact) • r

@[simp] lemma eval_invFlip (q : Edge) (v) : (invFlip q).eval v = 1-q.eval v/2 := by
  simp [invFlip]; ring
@[simp] lemma eval_reflect (q : Edge) (v) : (reflect q).eval v = flip (q.eval v) := by
  simp [reflect,flip]

namespace Ramp
variable (R : Ramp) (p : Params)

def smallTop :=
  Exact.lt (p.C+3/20) 2 && (0:Edge).le (p.length R.a) && (0:Edge).le R.φ &&
  (0:Edge).le R.c && Exact.le 0 R.m && Exact.le 0 p.K && (0:Edge).le R.ν

lemma small {R : Ramp} {p : Params} (hp : p.Proper) {v t : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (h : R.smallTop p)
    (ht : 0 ≤ t) : (R.atRow v).top hp.law R.m.real t < 2 := by
  simp only [smallTop,Bool.and_eq_true,Exact.le_iff,Exact.lt_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,_⟩ := h
  have hb : 0 ≤ hp.law.L (R.a.eval v) := by simpa [Params.eval_length _ hp] using Edge.mono hv b
  have hc : 0 ≤ R.φ.eval v := by simpa using Edge.mono hv c
  have hd : 0 ≤ R.c.eval v := by simpa using Edge.mono hv d
  have ha : hp.law.C+3/20 < 2 := by simpa [Law.C,Params.Proper.law] using a
  have he : 0 ≤ R.m.real := by simpa using e
  have hf : 0 ≤ hp.law.K := by simpa [Params.Proper.law] using f
  have hg : 0 ≤ (R.atRow v).V hp.law R.m.real t :=
    le_min (hb.trans (hp.law.L_mono (le_add_of_nonneg_right ht)))
      (le_min (add_nonneg hc (mul_nonneg hf ht)) (add_nonneg hd (mul_nonneg he ht)))
  unfold Shape.top; split <;> linarith only [hg,ha]

end Ramp

namespace Portion
variable (P : Portion) (R : Ramp) (p : Params)

def span := (p.length P.l).tile (p.length P.r)
def need := if P.cut then P.w else P.span p
def valid := !P.cut || ((P.span p).le 1 && (Face.const (3*p.D)).lt P.w)
def low :=
  R.a.le P.l && P.r.le R.lo &&
    (R.levels p (P.l-R.a) (P.r-R.a)).above (2-(2:Exact) • P.need p)

def right := invFlip P.l
def left := invFlip P.r
def ceiling :=
  R.levels p (P.right-R.high) (P.left-R.high)

def high :=
  R.hi.le P.left && P.right.le R.endp && R.smallTop p &&
  if P.cut then R.bend.le P.left && (P.ceiling R p).below (P.need p+Face.const (2-p.C))
  else P.right.le R.high ||
    (P.right.le R.bend && (P.ceiling R p).below (P.need p+Face.const (2-p.C-3/20)))

noncomputable section
variable {P R p} {v u : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Ioo (0:ℝ) 1) (hr : P.l.eval v < P.r.eval v)
    (hp : p.Proper)

lemma eval_span : (P.span p).eval v u = hp.law.L (P.x.eval v u) := by
  simp [span,x,Params.eval_length _ hp,Law.L,Law.b,Law.A,blend]; ring

lemma eval_ceiling : (P.ceiling R p).height v u =
    2-2*(R.atRow v).V hp.law R.m.real (1-P.x.eval v u/2-(R.atRow v).a-1.5) := by
  rw [ceiling,Ramp.level_eq _ _ _ hp]
  congr 3
  simp [Ramp.high,Ramp.atRow,left,right,x,blend]
  ring

variable [regime : Policy] {A : Register} (D : Stage A)

include hv hu in
lemma enough (b : P.valid A.p) {t}
    (he : (P.need A.p).eval v u ≤ t) :
    D.Enough P.cut (P.x.eval v u) (P.w.eval v u) t := by
  unfold Stage.Enough
  unfold need at he
  split
  · rename_i hc
    simp only [hc,ite_true] at he
    simp only [valid,hc,Bool.not_true,Bool.false_or,Bool.and_eq_true] at b
    have h₁ := Face.mono hv (Ioo_subset_Icc_self hu) b.1
    have h₂ := Face.strict hv (Ioo_subset_Icc_self hu) b.2
    exact ⟨by simpa [eval_span D.ok.params] using h₁,
      by simpa [Stage.law,Params.Proper.law] using h₂,he⟩
  rename_i hc
  simpa only [hc,Bool.false_eq_true,ite_false,eval_span D.ok.params] using he

include hv hu hr

lemma bottom (d : (R.atRow v).Fits D.law) (b : P.valid A.p) (g : P.low R A.p) :
    D.Payable d R.m.real (P.x.eval v u) (D.amount P.cut (P.x.eval v u) (P.w.eval v u)) := by
  simp only [low,Bool.and_eq_true] at g
  have hx : P.x.eval v u ∈ Ioo (P.l.eval v) (P.r.eval v) := by simpa [x] using blend_open hu hr
  refine D.low d ⟨(Edge.mono hv g.1.1).trans_lt hx.1,?_⟩ (enough hv hu D b ?_)
  · simpa [Ramp.atRow,Ramp.lo] using hx.2.trans_le (Edge.mono hv g.1.2)
  have he := Levels.upper hv (Ioo_subset_Icc_self hu) g.2
  rw [Ramp.level_eq _ _ _ D.ok.params] at he
  have eq : ((P.l-R.a).tile (P.r-R.a)).eval v u = P.x.eval v u-(R.atRow v).a := by
    simp [x,Ramp.atRow,blend]; ring
  rw [eq] at he
  norm_num only [Face.eval_sub,Face.eval_lit,Face.eval_smul,Exact.real_lit,Nat.cast_ofNat] at he
  change _ ≤ (R.atRow v).V D.ok.params.law _ _
  linarith only [he]

lemma upper (d : (R.atRow v).Fits D.law) (k : P.check) (b : P.valid A.p) (g : P.high R A.p) :
    D.Payable d R.m.real (1-P.x.eval v u/2)
      (D.amount P.cut (P.x.eval v u) (P.w.eval v u)) := by
  simp only [high,Bool.and_eq_true] at g
  obtain ⟨⟨⟨a,c⟩,e⟩,g⟩ := g
  let q := P.x.eval v u
  let r := 1-q/2
  let S := R.atRow v
  let t := r-S.a-1.5
  have hq : q ∈ Ioo (P.l.eval v) (P.r.eval v) := by simpa [q,x] using blend_open hu hr
  have hy : r ∈ Ioo (P.left.eval v) (P.right.eval v) := by
    simp only [r,right,left,eval_invFlip,mem_Ioo]
    constructor <;> linarith only [hq.1,hq.2]
  have hx : r ∈ Ioo (S.a+1+S.W) (S.a+S.J) :=
    ⟨by simpa [S,Ramp.atRow,Ramp.hi,Ramp.lo] using (Edge.mono hv a).trans_lt hy.1,
      by simpa [S,Ramp.atRow,Ramp.endp] using hy.2.trans_le (Edge.mono hv c)⟩
  have hk := Ioo_subset_Icc_self hu
  have hf : flip r = q := by unfold flip r; ring
  have ha : -0.5 < flip r := hf.symm ▸ lower k hv hk
  have short (hp : P.cut = false) (hr : t < 0) :
      D.Payable d R.m.real r (D.amount P.cut q (P.w.eval v u)) := by
    rw [hp,←hf]
    exact D.upper_full d hx ha (by change r < S.a+1.5; unfold t at hr; linarith)
  have long (ht : 0 ≤ t) (hn : t ≠ S.ν)
      (hh : (P.need A.p).eval v u ≤ S.top D.law R.m.real t) :
      D.Payable d R.m.real r (D.amount P.cut q (P.w.eval v u)) := by
    have hm := enough hv hu D b hh
    change D.Enough P.cut q _ _ at hm
    rw [← hf] at hm ⊢
    exact D.high d hx ha hn (Ramp.small D.ok.params hv e ht) hm
  split at g
  · rw [Bool.and_eq_true] at g
    have he := (Edge.mono hv g.1).trans_lt hy.1
    have hn : S.ν < t := by
      norm_num [Ramp.bend,Ramp.high] at he
      unfold t; simp [S,Ramp.atRow]; linarith
    have hv' : 0 ≤ S.ν := by
      simp only [Ramp.smallTop,Bool.and_eq_true] at e
      simpa [S,Ramp.atRow] using Edge.mono hv e.2
    apply long (hv'.trans hn.le) hn.ne'
    have hm := Levels.lower hv hk g.2
    rw [eval_ceiling D.ok.params,Face.eval_add,Face.eval_const] at hm
    have hy : (2-A.p.C).real = 2-D.law.C := by simp [Law.C,Stage.law,Params.Proper.law]
    rw [hy] at hm
    change _ ≤ 2-2*S.V D.law R.m.real t at hm
    rw [Shape.top,ite_eq_right hn.not_gt]; linarith only [hm]
  rename_i hc
  have hp := Bool.eq_false_iff.mpr hc
  rcases lt_or_ge t 0 with ht|ht
  · exact short hp ht
  simp only [Bool.or_eq_true,Bool.and_eq_true] at g
  rcases g with g|g
  · have he := hy.2.trans_le (Edge.mono hv g)
    norm_num [Ramp.high] at he
    simp only [t,S,Ramp.atRow] at ht; linarith
  have he := hy.2.trans_le (Edge.mono hv g.1)
  have hn : t < S.ν := by
    norm_num [Ramp.bend,Ramp.high] at he
    unfold t; simp [S,Ramp.atRow]; linarith
  apply long ht hn.ne
  have hm := Levels.lower hv hk g.2
  rw [eval_ceiling D.ok.params,Face.eval_add,Face.eval_const] at hm
  have hy : (2-A.p.C-3/20).real = 2-D.law.C-3/20 := by simp [Law.C,Stage.law,Params.Proper.law]
  rw [hy] at hm
  change _ ≤ 2-2*S.V D.law R.m.real t at hm
  rw [Shape.top,ite_eq_left hn]; linarith only [hm]

end
end Portion
end Shannon.Row
