module

public import Shannon.Settlement

@[expose] public section

/-! # Linear interpolation on an interval and its subintervals -/

namespace Shannon
open Set

structure Edge where
  l : Exact
  r : Exact

namespace Edge
variable (x y I : Edge) (a : Exact)

def const (a : Exact) : Edge := ⟨a,a⟩
def map (f : Exact → Exact) : Edge := ⟨f x.l,f x.r⟩
def zip (f : Exact → Exact → Exact) : Edge := ⟨f x.l y.l,f x.r y.r⟩
def le := Exact.le x.l y.l && Exact.le x.r y.r
def lt := Exact.lt x.l y.l && Exact.lt x.r y.r
def top := max x.l x.r
def bottom := min x.l x.r
def diff := x.r-x.l
def tile : Face := ⟨x.l,y.l,x.r,y.r⟩

instance (n : ℕ) : OfNat Edge n := ⟨const (ofNat(n))⟩
instance : Add Edge := ⟨fun x y => x.zip y (·+·)⟩
instance : Sub Edge := ⟨fun x y => x.zip y (·-·)⟩
instance : Neg Edge := ⟨fun x => x.map (-·)⟩
instance : SMul Exact Edge := ⟨fun a x => x.map (a*·)⟩
instance : Min Edge := ⟨fun x y => x.zip y min⟩
instance : Max Edge := ⟨fun x y => x.zip y max⟩

def sample := Exact.mix a x.l x.r
def restrict : Edge := ⟨x.sample I.l,x.sample I.r⟩
def unit := (0:Edge).le I && I.le 1

noncomputable section
variable (v u : ℝ)

def eval := blend v x.l.real x.r.real

@[simp] lemma eval_zero : x.eval 0 = x.l.real := by simp [eval]
@[simp] lemma eval_one : x.eval 1 = x.r.real := by simp [eval]
@[simp] lemma eval_const : (const a).eval v = a.real := by simp [eval,const]
@[simp] lemma eval_lit (n : ℕ) : (ofNat(n) : Edge).eval v = n := by
  change (const (ofNat(n))).eval v = _
  simp
@[simp] lemma eval_add : (x+y).eval v = x.eval v+y.eval v := by
  change (x.zip y (·+·)).eval v = _
  simp [zip,eval,blend_add]
@[simp] lemma eval_sub : (x-y).eval v = x.eval v-y.eval v := by
  change (x.zip y (·-·)).eval v = _
  simp [zip,eval,blend_sub]
@[simp] lemma eval_neg : (-x).eval v = -x.eval v := by
  change (x.map (-·)).eval v = _
  simp [map,eval,blend]; ring
@[simp] lemma eval_smul : (a • x).eval v = a.real*x.eval v := by
  change (x.map (a*·)).eval v = _
  simp [map,eval,blend_mul]
@[simp] lemma eval_tile : (x.tile y).eval v u = blend u (x.eval v) (y.eval v) :=
  blend_swap _ _ _ _ _ _
@[simp] lemma real_sample : (x.sample a).real = x.eval a.real := by simp [sample,eval]
@[simp] lemma eval_restrict : (x.restrict I).eval v = x.eval (I.eval v) := by
  simp only [eval,restrict,real_sample,blend_assoc]
@[simp] lemma real_diff : x.diff.real = x.r.real-x.l.real := by simp [diff]
@[simp] lemma real_bottom : x.bottom.real = min x.l.real x.r.real := by simp [bottom]
@[simp] lemma real_top : x.top.real = max x.l.real x.r.real := by simp [top]

variable {x y I v}

lemma mono (hv : v ∈ Icc (0:ℝ) 1) (h : x.le y) : x.eval v ≤ y.eval v := by
  simp only [le,Bool.and_eq_true,Exact.le_iff] at h
  exact blend_le hv h.1 h.2

lemma strict (hv : v ∈ Icc (0:ℝ) 1) (h : x.lt y) : x.eval v < y.eval v := by
  simp only [lt,Bool.and_eq_true,Exact.lt_iff] at h
  exact blend_lt hv h.1 h.2

lemma within (h : I.unit) (hv : v ∈ Icc (0:ℝ) 1) : I.eval v ∈ Icc (0:ℝ) 1 := by
  rw [unit,Bool.and_eq_true] at h
  exact ⟨by simpa using mono hv h.1,by simpa using mono hv h.2⟩

lemma lower (x : Edge) (hv : v ∈ Icc (0:ℝ) 1) : x.bottom.real ≤ x.eval v := by
  rw [real_bottom]; exact blend_lower hv (min_le_left _ _) (min_le_right _ _)

lemma upper (x : Edge) (hv : v ∈ Icc (0:ℝ) 1) : x.eval v ≤ x.top.real := by
  rw [real_top]; exact blend_upper hv (le_max_left _ _) (le_max_right _ _)


end
end Edge

namespace Face
variable (z : Face) (v u : ℝ)

def left : Edge := ⟨z.a,z.c⟩
def right : Edge := ⟨z.b,z.d⟩
def restrict (I : Edge) := (z.left.restrict I).tile (z.right.restrict I)

lemma across_eq : z.eval v u = blend u (z.left.eval v) (z.right.eval v) :=
  blend_swap _ _ _ _ _ _
@[simp] lemma eval_restrict (I : Edge) : (z.restrict I).eval v u = z.eval (I.eval v) u := by
  rw [restrict,Edge.eval_tile,Edge.eval_restrict,Edge.eval_restrict,z.across_eq]

@[fun_prop] lemma continuous (v) : Continuous (z.eval v) := by unfold eval; fun_prop

end Face
end Shannon
