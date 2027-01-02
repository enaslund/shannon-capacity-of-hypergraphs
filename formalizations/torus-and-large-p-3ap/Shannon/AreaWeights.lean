module

public import Shannon.Numerators

@[expose] public section

/-! # A common denominator for the data of one factor -/

namespace Shannon.Table

structure Weights where
  left : ℕ
  right : ℕ
  err : ℕ
  back : ℕ
  front : ℕ
  den : ℕ
  pos : 0 < den

namespace Weights
open Sample
variable (T : Table) (k : Exact) (D : ℕ) (s t : Sample) (hd : 0 < D)

def width := if Nat.beq (s.gap t) 0 then 1 else s.gap t
def mult := Nat.mul (Nat.mul (Nat.mul (Nat.mul 6 k.d) (Nat.mul T.n T.n)) D) (width s t)
def error :=
  Nat.mul (Nat.mul 3000000000 (Nat.sub k.p k.n))
    (Nat.mul (Nat.add (Nat.mul (Nat.mul T.n T.n) (s.gap t)) (Nat.mul D D)) (width s t))

lemma width_pos : 0 < width s t := by
  unfold width
  split
  · decide
  rename_i h
  exact Nat.pos_of_ne_zero fun he => h (by rw [he]; decide)

include hd in
lemma mult_pos : 0 < mult T k D s t := Nat.mul_pos (Nat.mul_pos
  (Nat.mul_pos (Nat.mul_pos (by decide) k.pos) (Nat.mul_pos T.pos T.pos)) hd) (width_pos s t)

def moment :=
  if Nat.beq (s.gap t) 0 then Nat.mul s.v (mult T k D s t)
  else Nat.mul (Nat.mul (Nat.mul 2 k.d) D) (s.advance t T)

def make : Weights :=
  let m := mult T k D s t
  ⟨Nat.mul (Nat.mul 2 s.v) m,Nat.mul (Nat.mul 2 t.v) m,error T k D s t,
    moment T k D t s,moment T k D s t,Nat.mul (Nat.mul 2000000000 D) m,
    Nat.mul_pos (Nat.mul_pos (by decide) hd) (mult_pos T k D s t hd)⟩

structure For (W : Weights) (x y : ℝ) : Prop where
  l : (W.left:ℝ) = T.spline.val x * W.den
  r : (W.right:ℝ) = T.spline.val y * W.den
  e : (W.err:ℝ) = (k.real*(x-y)^2/4+T.spline.tolerance k.real) * W.den
  b : (W.back:ℝ) = T.spline.moment y x * W.den
  f : (W.front:ℝ) = T.spline.moment x y * W.den

variable {T k D s t} {x y : ℝ}

include hd in
lemma moment_eq (h : T.Valid) (a : At T D s x) (b : At T D t y) :
    (moment T k D s t:ℝ) =
      T.spline.moment x y * (2000000000*D*mult T k D s t) := by
  unfold moment
  split
  · rename_i e
    have ee : s.gap t = 0 := Nat.eq_of_beq_eq_true e
    have hxy : x = y := by
      have hp : (0:ℝ) < D := by exact_mod_cast hd
      have hg := gap_eq s t
      rw [ee,Nat.cast_zero,a.pos,b.pos] at hg
      have hv := sub_eq_zero.mp (sq_eq_zero_iff.mp hg.symm)
      linarith [mul_right_cancel₀ hp.ne' hv]
    change (↑(s.v * mult T k D s t):ℝ) = _
    rw [Nat.cast_mul,a.value,Spline.moment,ite_eq_left hxy]
    ring
  rename_i e
  change (↑(2*k.d*D*s.advance t T):ℝ) = _
  have he : mult T k D s t = 6*k.d*(T.n*T.n)*D*s.gap t :=
    congrArg (Nat.mul _) (ite_eq_right e)
  rw [Nat.cast_mul,advance_eq h a b,he]
  push_cast; ring

lemma correct (h : T.Smooth k) (a : At T D s x) (b : At T D t y) :
    For T k (make T k D s t hd) x y := by
  have he : (↑(make T k D s t hd).den:ℝ) = 2000000000*D*mult T k D s t := by
    change (↑(2000000000*D*mult T k D s t):ℝ) = _
    push_cast; rfl
  constructor <;> rw [he]
  · change (↑(2*s.v*mult T k D s t):ℝ) = _
    push_cast; rw [a.value]; ring
  · change (↑(2*t.v*mult T k D s t):ℝ) = _
    push_cast; rw [b.value]; ring
  · change (↑(3000000000*(k.p-k.n)*((T.n*T.n*s.gap t+D*D)*width s t)):ℝ) =
      (k.real*(x-y)^2/4+k.real/(4*(T.n:ℝ)^2))*
      (2000000000*D*↑(6*k.d*(T.n*T.n)*D*width s t:ℕ))
    have hk : ((k.p-k.n:ℕ):ℝ) = k.real*k.d :=
      value_sub (mul_nonneg h.pos k.dpos.le) (by rw [Exact.real,div_mul_cancel₀ _ k.dne])
    have hn : (0:ℝ) < T.n := T.spline.positive
    push_cast
    rw [hk,gap_eq,a.pos,b.pos]
    field_simp; ring
  · have hm : mult T k D s t = mult T k D t s := by unfold mult width; rw [gap_swap s t]
    rw [hm]
    exact moment_eq hd h.toValid b a
  exact moment_eq hd h.toValid a b

end Weights
end Shannon.Table
