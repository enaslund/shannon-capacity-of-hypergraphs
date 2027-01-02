module

public import Shannon.Span

@[expose] public section

/-!
# Bilinear interpolation on a cell

The first parameter is the row input. The second runs over a
subinterval of that row. The subinterval can vary in length and
may degenerate at one end of the input range.
-/

namespace Shannon
open Set

structure Corners (α : Type) where
  a : α
  b : α
  c : α
  d : α
deriving Inhabited

namespace Corners
variable {α β γ δ : Type}

def fill (x : α) : Corners α := ⟨x,x,x,x⟩
def map (f : α → β) (x : Corners α) : Corners β := ⟨f x.a,f x.b,f x.c,f x.d⟩
def zip (f : α → β → γ) (x : Corners α) (y : Corners β) : Corners γ :=
  ⟨f x.a y.a,f x.b y.b,f x.c y.c,f x.d y.d⟩
def get (x : Corners α) (i j : Bool) :=
  if i then (if j then x.d else x.c) else (if j then x.b else x.a)
def check (p : α → β → Bool) (x : Corners α) (y : Corners β) :=
  p x.a y.a && p x.b y.b && p x.c y.c && p x.d y.d

@[simp] lemma get_zip (x : Corners α) (y : Corners β) (f : α → β → γ) (i j) :
    (zip f x y).get i j = f (x.get i j) (y.get i j) := by cases i <;> cases j <;> rfl

end Corners

abbrev Face := Corners Exact

lemma blend_lt {v a b c d : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (ha : a < c) (hb : b < d) :
    blend v a b < blend v c d := by
  rcases hv.1.eq_or_lt with h|h
  · rw [← h,blend_zero,blend_zero]; exact ha
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hv.2))
    (mul_lt_mul_of_pos_left hb h)

namespace Face
variable (x y : Face) (k : Exact)

def const (k : Exact) : Face := .fill k
def along (a b : Exact) : Face := ⟨a,a,b,b⟩
instance : Add Face := ⟨Corners.zip Exact.add⟩
instance : Neg Face := ⟨Corners.map Exact.neg⟩
instance : Sub Face := ⟨Corners.zip fun a b => a-b⟩
instance : SMul Exact Face := ⟨fun k => Corners.map (Exact.mul k)⟩
instance (k : ℕ) : OfNat Face k := ⟨const (ofNat(k))⟩

def le := x.check Exact.le y
def lt := x.check Exact.lt y

noncomputable section
variable (v u : ℝ)

def eval := blend v (blend u x.a.real x.b.real) (blend u x.c.real x.d.real)

@[simp] lemma eval_const : (const k).eval v u = k.real := by simp [eval,const,Corners.fill]
@[simp] lemma eval_along (b : Exact) : (along k b).eval v u = blend v k.real b.real := by
  simp [eval,along]
@[simp] lemma eval_lit (n : ℕ) : (ofNat(n) : Face).eval v u = n := by
  change (const (ofNat(n))).eval _ _ = _
  simp

@[simp] lemma eval_add : (x+y).eval v u = x.eval v u + y.eval v u := by
  change eval (Corners.zip (·+·) x y : Face) v u = _
  simp [eval,Corners.zip,blend_add]

@[simp] lemma eval_sub : (x-y).eval v u = x.eval v u - y.eval v u := by
  change eval (Corners.zip (·-·) x y : Face) v u = _
  simp [eval,Corners.zip,blend_sub]

@[simp] lemma eval_neg : (-x).eval v u = -x.eval v u := by
  change eval (Corners.map (-·) x : Face) v u = _
  simp [eval,Corners.map,blend]
  ring

@[simp] lemma eval_smul : (k • x).eval v u = k.real * x.eval v u := by
  change eval (Corners.map (k*·) x : Face) v u = _
  simp [eval,Corners.map,blend_mul]

variable {x y v u}

lemma mono (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (h : x.le y) :
    x.eval v u ≤ y.eval v u := by
  simp only [le,Corners.check,Bool.and_eq_true,Exact.le_iff] at h
  exact blend_le hv (blend_le hu h.1.1.1 h.1.1.2) (blend_le hu h.1.2 h.2)

lemma strict (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (h : x.lt y) :
    x.eval v u < y.eval v u := by
  simp only [lt,Corners.check,Bool.and_eq_true,Exact.lt_iff] at h
  exact blend_lt hv (blend_lt hu h.1.1.1 h.1.1.2) (blend_lt hu h.1.2 h.2)

lemma at_root (x : Face) (i j : Bool) :
    x.eval (if i then 1 else 0) (if j then 1 else 0) = (x.get i j).real := by
  cases i <;> cases j <;> simp [eval,Corners.get]

lemma above (x : Face) (h : (const (-1/2)).lt x = true) (i j : Bool) :
    -0.5 < (x.get i j).real := by
  have hi : (if i then 1 else 0:ℝ) ∈ Icc (0:ℝ) 1 := by split <;> simp
  have hj : (if j then 1 else 0:ℝ) ∈ Icc (0:ℝ) 1 := by split <;> simp
  have he := strict hi hj h
  rw [eval_const,at_root] at he
  norm_num at he ⊢; exact he

end
end Face
end Shannon
