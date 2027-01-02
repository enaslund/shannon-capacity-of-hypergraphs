module

public import Shannon.Edges

@[expose] public section

/-!
# Quadratic lower estimates

A chord and a multiple of the fixed quadratic v(1-v) suffice to
describe the estimate, including after restriction to a subinterval.
-/

namespace Shannon
open Set

structure Curve where
  values : Edge
  err : Exact

namespace Curve
variable (P Q : Curve) (I : Edge) (a : Exact)

def line (x : Edge) : Curve := ⟨x,0⟩

instance : Zero Curve := ⟨line 0⟩
instance : Add Curve := ⟨fun P Q => ⟨P.values+Q.values,P.err+Q.err⟩⟩
instance : SMul Exact Curve := ⟨fun a P => ⟨a • P.values,a*P.err⟩⟩

def bottom := P.values.bottom-max 0 P.err/4
def atPoint := P.values.sample a - a*(1-a)*P.err
def restrict : Curve :=
  ⟨⟨P.atPoint I.l,P.atPoint I.r⟩,P.err * I.diff^2⟩
def byLength (w : Edge) : Curve :=
  ⟨w.zip P.values (·*·),(P.err • w : Edge).top + w.diff*P.values.diff⟩

noncomputable section
variable (v : ℝ)

def eval := P.values.eval v - weight v*P.err.real

@[simp] lemma eval_line (x : Edge) : (line x).eval v = x.eval v := by simp [eval,line]
@[simp] lemma eval_zero : (0:Curve).eval v = 0 := by change (line 0).eval v = _; simp
@[simp] lemma eval_add : (P+Q).eval v = P.eval v + Q.eval v := by
  change eval ⟨_,_⟩ _ = _
  simp [eval]; ring
@[simp] lemma eval_smul : (a • P).eval v = a.real * P.eval v := by
  change eval ⟨_,_⟩ _ = _
  simp [eval]; ring
@[simp] lemma real_point : (P.atPoint a).real = P.eval a.real := by
  simp [eval,atPoint,weight,mul_assoc]
@[simp] lemma eval_restrict : (P.restrict I).eval v = P.eval (I.eval v) := by
  simp only [eval,restrict,Edge.eval,real_point,Exact.real_mul,Exact.real_pow,Edge.real_diff,
    weight,blend]
  ring

variable {v}

lemma lower (hv : v ∈ Icc (0:ℝ) 1) : P.bottom.real ≤ P.eval v := by
  rw [bottom,Exact.real_sub,Exact.real_div,Exact.real_lit,Exact.real_max,Exact.real_lit,
    Nat.cast_zero,eval]
  have he := mul_le_mul (weight_le v) (le_refl (max (0:ℝ) P.err.real))
    (le_max_left _ _) (by norm_num : (0:ℝ) ≤ 1/4)
  linarith [P.values.lower hv,mul_le_mul_of_nonneg_left (le_max_right 0 P.err.real) (weight_pos hv)]

lemma eval_length (w : Edge) (hv : v ∈ Icc (0:ℝ) 1) :
    (P.byLength w).eval v ≤ w.eval v * P.eval v := by
  have h := mul_le_mul_of_nonneg_left ((P.err • w : Edge).upper hv) (weight_pos hv)
  simp only [Edge.eval_smul] at h
  simp only [byLength,eval,Exact.real_add,Exact.real_mul,Edge.real_diff]
  calc
    _ = w.eval v*P.values.eval v - weight v*(P.err • w : Edge).top.real := by
      simp only [Edge.zip,Edge.eval,Exact.real_mul,weight,blend]
      ring
    _ ≤ _ := by linarith only [h]

end
end Curve

namespace Face
def avg (z : Face) := (1/2:Exact) • (z.left + z.right)

lemma avg_eval (z : Face) (v) : z.avg.eval v = mean (z.eval v) := by
  rw [avg,Edge.eval_smul,Edge.eval_add]
  simp_rw [show z.eval v = fun u => blend u (z.left.eval v) (z.right.eval v) from
    funext (z.across_eq v), mean.affine]
  norm_num; ring
end Face

namespace Patch
variable (P : Patch)

def avg : Curve := ⟨P.price.avg-Edge.const (P.cols/6+P.err),P.rows⟩
def restrict (I : Edge) : Patch :=
  let w := I.map fun x => x*(1-x)*P.rows
  ⟨P.price.restrict I-w.tile w,P.rows*I.diff^2,P.cols,P.err⟩

@[simp] lemma eval_restrict (I : Edge) (v u) :
    (P.restrict I).eval v u = P.eval (I.eval v) u := by
  simp only [restrict,eval,Face.eval_sub,Face.eval_restrict,Edge.eval_tile,
    Edge.eval,Edge.map,Edge.real_diff,Exact.real_mul,Exact.real_pow,Exact.real_sub,
    Exact.real_lit,Nat.cast_one,weight,blend]
  ring

lemma eval_avg (v) : P.avg.eval v = mean (P.eval v) := by
  have eq : P.eval v = fun u =>
      P.price.eval v u - (P.cols.real*(u*(1-u))+(weight v*P.rows.real+P.err.real)) := by
    ext u; unfold eval weight; ring
  rw [eq,mean.sub (P.price.continuous _) (by fun_prop),mean.add (by fun_prop) continuous_const,
    mean.mul,mean.margin]
  simp [avg,Curve.eval,Face.avg_eval,mean]
  ring

end Patch
end Shannon
