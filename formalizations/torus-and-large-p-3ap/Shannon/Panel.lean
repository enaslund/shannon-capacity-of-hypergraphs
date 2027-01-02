module

public import Shannon.Canvas

@[expose] public section

/-! # Verification of the ranges in one column -/

namespace Shannon.Row
open Set Face Canvas

structure Panel where
  K : Ticket
  b : Face
  c : Face
  x : Face
  x' : Face
  y : Face
  y' : Face

namespace Panel
variable (W : Panel) (C : Canvas) (p : Params) (j : Bool)

def base :=
  (0:Face).le W.b && W.c.le 2 &&
  (!j || (twiceF W.c).le (C.edge p + const (12*p.D))) &&
  (twiceF W.c).le (2+(2:Exact) • C.τ-(2:Exact) • C.last) &&
  (if j then C.l₁ else C.l₀).le W.b && (twiceF W.c).le C.u

def main :=
  (C.τ.le W.b || decide (W.K.test = .minus) &&
    W.y.le (C.neg p W.b) && W.y'.le (C.neg p W.c)) &&
  (!j || (twiceF W.c).le (C.edge p) || decide (W.K.test = .plus) &&
    W.y.le (C.pos p W.b) && W.y'.le (C.pos p W.c)) &&
  (j || C.h₀.le W.b || decide (W.K.route = .low) &&
    W.x.le (C.Q p W.b) && W.x'.le (C.Q p W.c)) &&
  (W.c.le C.h || decide (W.K.route = .high) &&
    W.x.le (C.R p W.b) && W.x'.le (C.R p W.c))

def internal :=
  (j || C.u.le (W.b+C.l₁) || (if C.shared then
    decide (W.K.test = .leg) && W.y.le (C.M₀ W.b) && W.y'.le (C.M₀ W.c) else
    decide (W.K.route = .low) && W.x.le (C.M₀ W.b) && W.x'.le (C.M₀ W.c))) &&
  (!j || C.u.le (W.b+C.l₀) || (if C.shared then
    decide (W.K.test = .leg) && W.y.le (C.M₁ W.b) && W.y'.le (C.M₁ W.c) else
    decide (W.K.route = .low) && W.x.le (C.M₁ W.b) && W.x'.le (C.M₁ W.c))) &&
  ((twiceF W.c).le (C.l₀+C.l₁) || (if C.shared then
    decide (W.K.test = .plus) && !W.K.twin && W.y.le (C.M W.b) && W.y'.le (C.M W.c) else
    decide (W.K.route = .high) && W.x.le (C.M W.b) && W.x'.le (C.M W.c)))

def clear := W.base C p j && W.main C p j && W.internal C j

variable {W C p j} {v u : ℝ} (h : p.Proper)
  (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
include hv hu

local macro "check_face " h:ident hv:ident hu:ident k:ident : tactic =>
  `(tactic| (
    have hh := Face.mono $hv $hu $k
    simp [eval_twice,eval_neg _ _ $h,eval_pos _ _ $h,eval_edge _ $h,eval_Q _ _ $h,eval_R _ _ $h,
      eval_M₀,eval_M₁,eval_M] at hh
    exact hh))

omit hv hu in
private theorem alternatives {a b j : Bool} :
    (if j then a else b) = true ↔ (j = true → a = true) ∧ (¬ j = true → b = true) := by
  cases j <;> simp

set_option maxHeartbeats 700000 in
lemma span (z : W.clear C p j = true) :
    W.K.Span (C.board v u) h.law (C.r.eval v u) (C.last.eval v u) (index j)
      (W.b.eval v u) (W.c.eval v u) (W.x.eval v u) (W.x'.eval v u)
      (W.y.eval v u) (W.y'.eval v u) := by
  simp only [clear,base,main,internal,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq,alternatives] at z
  obtain ⟨⟨⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩,⟨⟨⟨a,b⟩,c⟩,d⟩⟩,⟨⟨l,r⟩,t⟩⟩ := z
  refine ⟨index_eq j,⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · check_face h hv hu h₁
  · check_face h hv hu h₂
  · intro hj
    have k := h₃.resolve_left (by simp [(index_one j).mp hj])
    check_face h hv hu k
  · have hh := Face.mono hv hu h₄
    simp [eval_twice] at hh
    exact hh
  · cases j <;> simpa [board] using Face.mono hv hu h₅
  · check_face h hv hu h₆
  · rcases a with e|⟨⟨e,f⟩,g⟩
    · exact .inl (Face.mono hv hu e)
    exact .inr ⟨e,by check_face h hv hu f,by check_face h hv hu g⟩
  · intro hj
    rcases b with (e|e)|⟨⟨e,f⟩,g⟩
    · simp [e] at hj
    · left; check_face h hv hu e
    exact .inr ⟨e,by check_face h hv hu f,by check_face h hv hu g⟩
  · intro hj
    rcases c with (e|e)|⟨⟨e,f⟩,g⟩
    · simp [e] at hj
    · exact .inl (Face.mono hv hu e)
    exact .inr ⟨e,by check_face h hv hu f,by check_face h hv hu g⟩
  · rcases d with e|⟨⟨e,f⟩,g⟩
    · exact .inl (Face.mono hv hu e)
    exact .inr ⟨e,by check_face h hv hu f,by check_face h hv hu g⟩
  · intro hj
    rcases l with (e|e)|e
    · simp [e] at hj
    · left; check_face h hv hu e
    right
    split
    · rename_i m
      obtain ⟨⟨a,b⟩,c⟩ := e.1 m
      exact ⟨a,by check_face h hv hu b,by check_face h hv hu c⟩
    rename_i m
    obtain ⟨⟨a,b⟩,c⟩ := e.2 m
    exact ⟨a,by check_face h hv hu b,by check_face h hv hu c⟩
  · intro hj
    rcases r with (e|e)|e
    · simp [e] at hj
    · left; check_face h hv hu e
    right
    split
    · rename_i m
      obtain ⟨⟨a,b⟩,c⟩ := e.1 m
      exact ⟨a,by check_face h hv hu b,by check_face h hv hu c⟩
    rename_i m
    obtain ⟨⟨a,b⟩,c⟩ := e.2 m
    exact ⟨a,by check_face h hv hu b,by check_face h hv hu c⟩
  rcases t with e|e
  · left; check_face h hv hu e
  right
  split
  · rename_i m
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := e.1 m
    exact ⟨a,b,by check_face h hv hu c,by check_face h hv hu d⟩
  rename_i m
  obtain ⟨⟨a,b⟩,c⟩ := e.2 m
  exact ⟨a,by check_face h hv hu b,by check_face h hv hu c⟩

end Panel
end Shannon.Row
