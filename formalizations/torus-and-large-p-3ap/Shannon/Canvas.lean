module

public import Shannon.Face

@[expose] public section

/-! # A board over a range of inputs and readings -/

namespace Shannon.Row
open Set Face

structure Canvas where
  shared : Bool
  m : Exact
  τ : Face
  l₀ : Face
  l₁ : Face
  u : Face
  d₀ : Face
  d₁ : Face
  h : Face
  h₀ : Face
  r : Face
  last : Face

namespace Canvas

variable (C : Canvas) (p : Params) (z : Face)

def twiceF := (2:Exact) • z-2
def Q := const (p.E-13/12-2*p.D)+p.B • C.r + (1/2:Exact) • (z-C.τ)
def R := const (p.Δ+1) - (2:Exact) • C.Q p z
def edge := const (1-4*p.E)+(2:Exact) • C.τ
def M₀ := C.d₀+C.m • z
def M₁ := C.d₁+C.m • z
def M := -(C.d₀+C.d₁)-C.m • twiceF z
def neg := const (2*p.α) - p.μ • (C.τ-z) + p.κ • (2-(2:Exact) • C.r)
def pos := const (2*p.α) - (p.μ/4) • (twiceF z-C.edge p) + p.κ • C.r

def index (j : Bool) : ℝ := if j then 1 else 0

lemma index_eq (j) : index j=0 ∨ index j=1 := by cases j <;> simp [index]
@[simp] lemma index_false : index false = 0 := rfl
@[simp] lemma index_true : index true = 1 := rfl
@[simp] lemma index_zero (j) : index j=0 ↔ j=false := by cases j <;> simp
@[simp] lemma index_one (j) : index j=1 ↔ j=true := by cases j <;> simp

noncomputable section
variable {p} (h : p.Proper) (v t : ℝ)

def board : Board :=
  ⟨C.shared,C.τ.eval v t,C.h.eval v t,C.h₀.eval v t,C.l₀.eval v t,C.l₁.eval v t,
    C.u.eval v t,C.d₀.eval v t,C.d₁.eval v t,C.m.real⟩

lemma eval_twice : (twiceF z).eval v t = twice (z.eval v t) := by simp [twiceF,twice]

lemma eval_Q :
    (C.Q p z).eval v t = h.law.Q (C.r.eval v t) (C.τ.eval v t) (z.eval v t) := by
  simp [Q,Law.Q,Params.Proper.law]; ring

lemma eval_R :
    (C.R p z).eval v t = h.law.R (C.r.eval v t) (C.τ.eval v t) (z.eval v t) := by
  simp [R,Law.R,eval_Q _ _ h,Params.Proper.law,Law.Δ]

lemma eval_edge : (C.edge p).eval v t = h.law.edge (C.τ.eval v t) := by
  simp [edge,Law.edge,Params.Proper.law]

lemma eval_M₀ :
    (C.M₀ z).eval v t = (C.board v t).M₀ (z.eval v t) := by
  simp [M₀,Board.M₀,board]

lemma eval_M₁ :
    (C.M₁ z).eval v t = (C.board v t).M₁ (z.eval v t) := by
  simp [M₁,Board.M₁,board]

lemma eval_M : (C.M z).eval v t = (C.board v t).M (z.eval v t) := by
  simp [M,eval_twice,Board.M,board]

lemma eval_neg : (C.neg p z).eval v t =
    h.law.rebate (flip (C.r.eval v t)) (C.τ.eval v t-z.eval v t) := by
  simp [neg,Law.rebate,flip,Law.μ,Params.Proper.law]

lemma eval_pos : (C.pos p z).eval v t =
    h.law.rebate (C.r.eval v t) ((twice (z.eval v t)-h.law.edge (C.τ.eval v t))/4) := by
  simp [pos,eval_twice,eval_edge _ h,Law.rebate,Law.μ,Params.Proper.law]; ring

end
end Canvas
end Shannon.Row
