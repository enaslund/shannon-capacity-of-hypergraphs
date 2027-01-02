module

public import Shannon.Quadrature

@[expose] public section

/-!
# Integer arithmetic for the product rule

Use a common denominator for all the arguments in one quadrature.
The first three columns below are the numerators of the price and
its first two primitives. The sample at X/D is taken with origin
at −1/2.
-/

namespace Shannon.Table
open Set

structure Sample where
  x : ℕ
  v : ℕ
  a : ℕ
  b : ℕ

namespace Sample
variable (T : Table) (D X : ℕ) (hd : 0 < D)

def point : Exact := ⟨Nat.mul 2 X,D,Nat.mul 2 D,Nat.mul_pos (by decide) hd⟩

def secondNum (p : Exact) :=
  let i := T.slot p
  let v := stride p
  let w := T.offset p
  let s := Nat.mul v v
  Nat.add (Nat.mul (Nat.mul (T.b i) s) v) (Nat.mul w
    (Nat.add (Nat.mul (Nat.mul 3 (T.a i)) s) (Nat.mul w
      (Nat.add (Nat.mul (Nat.mul 3 (T.w i)) v) (Nat.mul (T.gap i) w)))))

def read : Sample :=
  let p := point D X hd
  ⟨Nat.mul 4 X,(T.atValue p).p,(T.atArea p).p,secondNum T p⟩

structure At (s : Sample) (x : ℝ) : Prop where
  pos : (s.x:ℝ) = (x+1/2)*D
  value : (s.v:ℝ) = T.spline.val x * (1000000000*D)
  first : (s.a:ℝ) = T.spline.integral 1 x * (2000000000*T.n*D^2)
  second : (s.b:ℝ) = T.spline.integral 2 x * (6000000000*T.n^2*D^3)

noncomputable section
variable {T D X}

def coord (D X : ℕ) : ℝ := (X:ℝ)/D-1/2

lemma real_point : (point D X hd).real = coord D X := by
  have he : (0:ℝ) < D := by exact_mod_cast hd
  change (↑(2*X:ℕ)-(D:ℝ))/↑(2*D:ℕ) = _
  unfold coord; push_cast; field_simp

lemma coord_ge (D X : ℕ) : -0.5 ≤ coord D X := by
  unfold coord; linarith [show (0:ℝ) ≤ (X:ℝ)/D by positivity]

lemma at_sample (h : T.Valid) : At T (4*D) (read T D X hd) (coord D X) := by
  let p := point D X hd
  have hp : -0.5 ≤ p.real := by rw [real_point]; exact coord_ge _ _
  have hv := h.atValue p
  have ha := h.atArea p hp
  have hb := h.atSecond p hp
  have eq (q : Exact) (x : ℝ) (he : q.real = x) (hz : q.n = 0) :
      (q.p:ℝ) = x*q.d := by
    rwa [Exact.real,hz,Nat.cast_zero,sub_zero,div_eq_iff q.dne] at he
  have hv' := eq _ _ hv rfl
  have ha' := eq _ _ ha rfl
  have hb' := eq _ _ hb rfl
  have hg : stride p = 4*D := by change 2*(2*D)=4*D; ring
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  constructor
  · change (↑(4*X:ℕ):ℝ) = _
    unfold coord; push_cast; field_simp; ring
  · change (↑(T.atValue p).p:ℝ) = _
    rw [hv',show (T.atValue p).d = 1000000000*stride p by rfl,hg,real_point]
    push_cast; ring
  · change (↑(T.atArea p).p:ℝ) = _
    rw [ha',show (T.atArea p).d = 2000000000*T.n*(stride p*stride p) by rfl,hg,real_point]
    push_cast; ring
  change (↑(T.atSecond p).p:ℝ) = _
  rw [hb',show (T.atSecond p).d = 6000000000*T.n*T.n*(stride p*stride p)*stride p by rfl,hg,real_point]
  push_cast; ring

end
end Sample
end Shannon.Table
