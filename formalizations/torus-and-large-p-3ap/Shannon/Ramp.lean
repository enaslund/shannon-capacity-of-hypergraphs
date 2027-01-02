module

public import Shannon.Shape

@[expose] public section

/-! # Checking the geometric inequalities at both ends of an input range -/

namespace Shannon.Row
open Set Edge

namespace Params
variable (p : Params) (x : Edge)

def lower := Edge.const (-1/3-p.d)-p.g • x
def upper := Edge.const p.β + p.B • x
def length := p.upper x - p.lower x
def charge (r : Edge) := p.μ • (p.upper x-r)-Edge.const p.α+p.κ • x

variable {p} (h : p.Proper) (v : ℝ)
lemma eval_lower : (p.lower x).eval v = h.law.A (x.eval v) := by
  simp [lower,Proper.law,Law.A]
lemma eval_upper : (p.upper x).eval v = h.law.b (x.eval v) := by
  simp [upper,Proper.law,Law.b,Law.β]
lemma eval_length : (p.length x).eval v = h.law.L (x.eval v) := by
  rw [length,Edge.eval_sub,eval_upper _ h,eval_lower _ h]; rfl
lemma eval_charge (r) : (p.charge x r).eval v = h.law.firstFee (x.eval v) (r.eval v) := by
  simp [charge,Law.firstFee,Law.fee,Law.μ,Proper.law,upper,Law.b,Law.β]

end Params

structure Ramp extends Shape Edge where
  m : Exact
  θ : Exact

namespace Ramp
variable (R : Ramp) (p : Params)

def restrict (I : Edge) : Ramp :=
  ⟨⟨R.x.restrict I,R.a.restrict I,R.J.restrict I,R.W.restrict I,R.φ.restrict I,
     R.c.restrict I,R.ν.restrict I⟩,R.m,R.θ⟩

def lo := R.a+1
def hi := R.lo+R.W
def endp := R.a+R.J
def high := R.a+const (3/2)
def bend := R.high+R.ν
def border := p.upper R.x-const (3*p.D)
def env (w : Edge) := R.φ+p.K • w
def line (w : Edge) := R.c+R.m • w
def after (w : Edge) := (2:Exact) • (p.length (R.a+w))-1

def geometry :=
  (p.lower R.x).le R.a && (const (-1/2)).lt R.a && R.endp.le (p.upper R.x) &&
  (0:Edge).le R.W && ((2:Exact) • R.J-3).le R.W && ((2:Exact) • R.W).le 1 &&
  (1+R.W).le R.J && (p.length (p.lower R.x + const (3*p.d))).le 1 &&
  (p.length (R.a+(2:Exact) • R.W)).lt 2 && (p.length (R.a+R.W)).lt 1 &&
  (R.J.le (const (3/2)) || (p.length (-1-(2:Exact) • R.a)).le 1) &&
  R.φ.le (const (p.C/3)+p.K • (R.a+const (1/3))+p.η • R.x) &&
  (R.J.le (1+R.W) || (p.lower R.x+const (3*p.d)).le (R.a+R.W))

noncomputable section
variable (v : ℝ)
def atRow : Shape ℝ :=
  ⟨R.x.eval v,R.a.eval v,R.J.eval v,R.W.eval v,R.φ.eval v,R.c.eval v,R.ν.eval v⟩

@[simp] lemma at_restrict (I : Edge) :
    (R.restrict I).atRow v = R.atRow (I.eval v) := by simp [atRow,restrict]

variable {p R v} (h : p.Proper)

local macro "compare_edges " hv:ident z:ident h:ident : tactic =>
  `(tactic| (
    first | have he := Edge.mono $hv $z | have he := Edge.strict $hv $z
    norm_num [endp,Params.eval_length _ $h,Params.eval_upper _ $h,Params.eval_lower _ $h,
      atRow] at he ⊢
    first | exact he | linarith only [he]))

lemma fits (hv : v ∈ Icc (0:ℝ) 1) (z : R.geometry p) : (R.atRow v).Fits h.law := by
  simp only [geometry,Bool.and_eq_true,Bool.or_eq_true] at z
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩,k⟩,l⟩,n⟩,o⟩ := z
  constructor
  · compare_edges hv a h
  · compare_edges hv b h
  · compare_edges hv c h
  · compare_edges hv d h
  · compare_edges hv e h
  · compare_edges hv f h
  · compare_edges hv g h
  · compare_edges hv i h
  · compare_edges hv j h
  · compare_edges hv k h
  · rcases l with l|l
    · left; compare_edges hv l h
    right; compare_edges hv l h
  · have he := Edge.mono hv n
    simpa [atRow,Params.Proper.law,Law.Φ,Law.C] using he
  rcases o with o|o
  · left; compare_edges hv o h
  right; compare_edges hv o h

end
end Ramp
end Shannon.Row
