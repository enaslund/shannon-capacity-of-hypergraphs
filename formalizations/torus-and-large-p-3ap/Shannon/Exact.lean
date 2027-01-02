module

public import Shannon.Table

@[expose] public section

/-!
# Exact arithmetic for the verification programs

A number is a difference of two naturals divided by a positive
natural. Numerators need no normalization. In particular neither
multiplication nor comparison performs a sign split. Addition
arranges a common denominator to limit the size of the integers.
-/

namespace Shannon

structure Exact where
  p : ℕ
  n : ℕ
  d : ℕ
  pos : 0 < d

namespace Exact

def natural (k : ℕ) : Exact := ⟨k,0,1,Nat.one_pos⟩
instance (k : ℕ) : OfNat Exact k := ⟨natural k⟩

def rat (n d : ℕ) (h : 0 < d := by decide) : Exact := ⟨n,0,d,h⟩

def add (x y : Exact) : Exact :=
  if Nat.beq x.d y.d then ⟨Nat.add x.p y.p,Nat.add x.n y.n,x.d,x.pos⟩
  else
    let g := Nat.gcd x.d y.d
    let u := Nat.div x.d g
    let v := Nat.div y.d g
    ⟨Nat.add (Nat.mul x.p v) (Nat.mul y.p u),
      Nat.add (Nat.mul x.n v) (Nat.mul y.n u), Nat.mul u y.d,
      Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd x.pos (Nat.gcd_dvd_left _ _))
        (Nat.gcd_pos_of_pos_left _ x.pos)) y.pos⟩

def mul (x y : Exact) : Exact :=
  ⟨Nat.add (Nat.mul x.p y.p) (Nat.mul x.n y.n),
    Nat.add (Nat.mul x.n y.p) (Nat.mul x.p y.n),Nat.mul x.d y.d,Nat.mul_pos x.pos y.pos⟩

def neg (x : Exact) : Exact := ⟨x.n,x.p,x.d,x.pos⟩

def inv (x : Exact) : Exact :=
  if h : x.n < x.p then ⟨x.d,0,Nat.sub x.p x.n,Nat.sub_pos_of_lt h⟩
  else if h : x.p < x.n then ⟨0,x.d,Nat.sub x.n x.p,Nat.sub_pos_of_lt h⟩ else 0

def le (x y : Exact) : Bool :=
  Nat.ble (Nat.add (Nat.mul x.p y.d) (Nat.mul y.n x.d))
    (Nat.add (Nat.mul y.p x.d) (Nat.mul x.n y.d))

instance : Add Exact := ⟨add⟩
instance : Neg Exact := ⟨neg⟩
instance : Sub Exact := ⟨fun x y => add x (neg y)⟩
instance : Mul Exact := ⟨mul⟩
instance : Inv Exact := ⟨inv⟩
instance : Div Exact := ⟨fun x y => mul x (inv y)⟩
instance : Min Exact := ⟨fun x y => if le x y then x else y⟩
instance : Max Exact := ⟨fun x y => if le x y then y else x⟩

def power (x : Exact) : ℕ → Exact
  | 0 => 1
  | k+1 => mul x (power x k)

instance : Pow Exact ℕ := ⟨power⟩

noncomputable section
def real (x : Exact) : ℝ := ((x.p:ℝ)-x.n)/x.d

variable (x y : Exact)

lemma dpos : (0:ℝ) < x.d := by exact_mod_cast x.pos
lemma dne : (x.d:ℝ) ≠ 0 := x.dpos.ne'

@[simp] lemma real_natural (n) : (natural n).real = n := by simp [real,natural]
@[simp] lemma real_lit (n) : (ofNat(n) : Exact).real = (n:ℝ) := real_natural n
@[simp] lemma real_rat (n d) (h : 0 < d) : (rat n d h).real = (n:ℝ)/d := by simp [real,rat]

@[simp] lemma real_neg : (-x).real = -x.real := by
  change (neg x).real = _
  simp only [neg,real]; ring

@[simp] lemma real_mul : (x*y).real = x.real*y.real := by
  change ((↑(x.p*y.p+x.n*y.n):ℝ)-↑(x.n*y.p+x.p*y.n))/↑(x.d*y.d) = _
  unfold real; push_cast; rw [div_mul_div_comm]; congr 1; ring

@[simp] lemma real_add : (x+y).real = x.real+y.real := by
  change (add x y).real = _
  unfold add
  split
  · rename_i h
    have he := Nat.eq_of_beq_eq_true h
    change ((↑(x.p+y.p):ℝ)-↑(x.n+y.n))/x.d = _
    unfold real; push_cast; rw [he,← add_div]; ring
  let g := Nat.gcd x.d y.d
  let u := x.d/g
  let v := y.d/g
  have hv : (u:ℝ)*y.d = (v:ℝ)*x.d := by
    have hu : u*g = x.d := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hw : v*g = y.d := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have he : u*y.d=v*x.d := by rw [← hw,← hu]; ring
    exact_mod_cast he
  have hu : (0:ℝ) < u := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd x.pos (Nat.gcd_dvd_left x.d y.d))
      (Nat.gcd_pos_of_pos_left _ x.pos)
  change ((↑(x.p*v+y.p*u):ℝ)-↑(x.n*v+y.n*u))/↑(u*y.d) = _
  unfold real; push_cast
  have hx := x.dpos
  have hy := y.dpos
  field_simp
  linarith only [congrArg ((x.p:ℝ)*·) hv,congrArg ((x.n:ℝ)*·) hv]

@[simp] lemma real_sub : (x-y).real = x.real-y.real := by
  rw [show x-y=x + -y from rfl,real_add,real_neg,sub_eq_add_neg]

@[simp] lemma real_inv : (x⁻¹).real = (x.real)⁻¹ := by
  change (inv x).real = _
  unfold inv
  split
  · rename_i h
    change ((x.d:ℝ)-(0:ℕ))/↑(x.p-x.n) = _
    rw [real,Nat.cast_sub h.le,inv_div,Nat.cast_zero,sub_zero]
  split
  · rename_i h
    change (((0:ℕ):ℝ)-x.d)/↑(x.n-x.p) = _
    rw [real,Nat.cast_sub h.le,inv_div,Nat.cast_zero,zero_sub,neg_div,← div_neg,neg_sub]
  have he : x.p = x.n := by omega
  simp [real_lit,show x.real = 0 by simp [real,he]]

@[simp] lemma real_div : (x/y).real = x.real/y.real := by
  rw [show x/y=x*y⁻¹ from rfl,real_mul,real_inv,div_eq_mul_inv]

@[simp] lemma real_pow (k : ℕ) : (x^k).real = x.real^k := by
  induction k with
  | zero => change (1:Exact).real = _; simp
  | succ k ih => rw [show x^(k+1)=x*x^k from rfl,real_mul,ih,pow_succ']

@[simp] lemma le_iff : le x y = true ↔ x.real ≤ y.real := by
  change Nat.ble (x.p*y.d+y.n*x.d) (y.p*x.d+x.n*y.d) = true ↔ _
  rw [Nat.ble_eq,real,real,div_le_div_iff₀ x.dpos y.dpos,← Nat.cast_le (α := ℝ)]
  push_cast
  constructor <;> intro h <;> linarith only [h]

@[simp] lemma real_min : (min x y).real = min x.real y.real := by
  change (if le x y then x else y).real = _
  simp only [le_iff,min_def]; split <;> rfl

@[simp] lemma real_max : (max x y).real = max x.real y.real := by
  change (if le x y then y else x).real = _
  simp only [max_def,le_iff]; split <;> rfl

end
end Exact
end Shannon
