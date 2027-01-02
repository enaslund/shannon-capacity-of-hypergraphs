module

public import Shannon.Cells

@[expose] public section

/-! # Collecting a column's revenue on a subinterval of inputs -/

namespace Shannon.Row
open Set Alphabet

namespace Settlement

def restrict (D : Settlement) (I : Edge) : Settlement :=
  ⟨D.price.restrict I,D.exits.restrict I⟩

@[simp] lemma due_restrict (D : Settlement) (I : Edge) (v u s : ℝ) :
    (D.restrict I).due v u s = D.due (I.eval v) u s := by simp [due,restrict]

end Settlement

namespace Params

def feeFace (p : Params) (x l r : Edge) := (p.charge x l).tile (p.charge x r)

lemma fee_face {p : Params} (h : p.Proper) (x l r : Edge) (v u) :
    (p.feeFace x l r).eval v u = h.law.firstFee (x.eval v) ((l.tile r).eval v u) := by
  rw [feeFace,Edge.eval_tile,eval_charge _ h,eval_charge _ h,Edge.eval_tile]
  unfold Law.firstFee Law.fee blend; ring

end Params

namespace Cell
variable (K : Cell) (A : Register) (joint : Bool) (R : Ramp) (I : Edge)

def free := (K.high R).le (R.border A.p)
def part := (K.T.run A joint).restrict I
def width := (K.high R).restrict I - (K.low R).restrict I
def fee := A.p.feeFace (R.x.restrict I) ((K.low R).restrict I) ((K.high R).restrict I)

def check :=
  K.free A R ||
    ((K.part A joint I).price.check && (Face.const (-1/2)).lt (K.fee A R I))

def revenue : Revenue :=
  let P := K.part A joint I
  if K.free A R then P.plain (K.width R I)
  else P.charged (K.width R I) A.toBook (K.fee A R I)

noncomputable section
variable [regime : Policy] {K A joint R I} {v u : ℝ}

omit regime in
lemma same (x y : Edge) (I : Edge) (v u) :
    ((x.restrict I).tile (y.restrict I)).eval v u = (x.tile y).eval (I.eval v) u := by simp

lemma bound (D : Stage A) (mode : joint = false → regime.split)
    (hk : K.verify R A joint) (h : K.check A joint R I) (hi : I.unit)
    (hv : v ∈ Icc (0:ℝ) 1) (d : (R.atRow (I.eval v)).Fits D.law) :
    D.a/(2*A.p.c.real)*(K.revenue A joint R I).eval v D.s ≤
      (D.stream d R.m.real).pay ((K.low R).eval (I.eval v)) ((K.high R).eval (I.eval v)) := by
  have hy := Edge.within hi hv
  have he := hk
  simp only [verify,outer,Bool.and_eq_true] at he
  have ha := div_nonneg D.ha.1.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) D.cp.le)
  let l := (K.low R).restrict I
  let r := (K.high R).restrict I
  let P := K.part A joint I
  have hl : l.eval v ≤ r.eval v := by
    simpa only [l,r,low,high,Edge.eval_restrict,Edge.eval_add] using
      add_le_add (le_refl (R.lo.eval (I.eval v))) (Edge.mono hy he.1.1.1.1.1.1.1.2)
  have ht (u) (hu : u ∈ Ioo (0:ℝ) 1) (hr : l.eval v < r.eval v) :
      D.Payable d R.m.real ((l.tile r).eval v u) (D.a/(2*A.p.c.real)*P.due v u D.s) := by
    have hh : K.l.eval (I.eval v) < K.r.eval (I.eval v) := by
      simpa [l,r,low,high] using hr
    rw [show (l.tile r).eval v u = _ from same (K.low R) (K.high R) I v u]
    simp only [P,part,Settlement.due_restrict]
    exact payable hy hu hh D mode d hk
  rw [← Edge.eval_restrict,← Edge.eval_restrict]
  simp only [check,Bool.or_eq_true,Bool.and_eq_true] at h
  unfold revenue
  dsimp only
  split
  · rename_i he
    have hb := Edge.mono hy he
    have hc : r.eval v ≤ D.law.b (R.x.eval (I.eval v))-3*D.law.D := by
      simpa [r,Ramp.border,Params.eval_upper _ D.ok.params] using! hb
    exact P.clear _ ha D.hs.1 hv hl fun u hu hr =>
      (ht u hu hr).free (by rw [Edge.eval_tile]; exact (blend_open hu hr).2.trans_le hc)
  rename_i hn
  have hz := h.resolve_left hn
  refine P.bill _ ha D.hs.1 hv hl D.ok.toSound D.hs.2 hz.1 hz.2 ?_
  intro u hu hr
  have hx := Face.strict hv (Ioo_subset_Icc_self hu) hz.2
  rw [fee,Params.fee_face D.ok.params,Edge.eval_restrict] at hx ⊢
  rw [Face.eval_const] at hx
  apply (ht u hu hr).charged
  norm_num [Stage.law,Ramp.atRow,l,r] at hx ⊢
  exact hx

end
end Cell
end Shannon.Row
