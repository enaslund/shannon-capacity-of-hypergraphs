module

public import Shannon.Face

@[expose] public section

/-!
# Chord error of the area of a strip

In a product of a price and a length both factors can vary. Keeping
the signed covariance is useful near a strip of vanishing length.
-/

namespace Shannon
open Set

noncomputable def weight (v : ℝ) := v*(1-v)

lemma weight_pos {v} (h : v ∈ Icc (0:ℝ) 1) : 0 ≤ weight v :=
  mul_nonneg h.1 (sub_nonneg.mpr h.2)

lemma weight_le (v) : weight v ≤ 1/4 := by unfold weight; linarith [sq_nonneg (v-1/2)]

lemma blend_upper {v a b c : ℝ} (h : v ∈ Icc (0:ℝ) 1) (ha : a ≤ c) (hb : b ≤ c) :
    blend v a b ≤ c := by simpa using blend_le h ha hb

lemma blend_lower {v a b c : ℝ} (h : v ∈ Icc (0:ℝ) 1) (ha : c ≤ a) (hb : c ≤ b) :
    c ≤ blend v a b := by simpa using blend_le h ha hb

lemma max_blend {v a b c d r : ℝ} (h : v ∈ Icc (0:ℝ) 1)
    (ha : a*c ≤ r) (hb : (a*d+b*c)/2 ≤ r) (hc : b*d ≤ r) :
    blend v a b * blend v c d ≤ r := by
  have ht := blend_upper h (blend_upper h ha hb) (blend_upper h hb hc)
  unfold blend at *
  linarith only [ht]

namespace Face
variable (x y : Face) (z : Exact)

def dot : Face := Corners.zip (·*·) x y
def upper := max (max x.a x.b) (max x.c x.d)
def lower := min (min x.a x.b) (min x.c x.d)

def rowL := x.c-x.a
def rowR := x.d-x.b
def colL := x.b-x.a
def colR := x.d-x.c

def covV := max (max (x.rowL*y.rowL) (x.rowR*y.rowR)) ((x.rowL*y.rowR+x.rowR*y.rowL)/2)
def covU := max (x.colL*y.colL) (x.colR*y.colR)

noncomputable section
variable {v u : ℝ} (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1)
include hv hu

lemma top : x.eval v u ≤ x.upper.real := by
  simp only [upper,Exact.real_max]
  apply blend_upper hv
  · exact (blend_upper hu (le_max_left _ _) (le_max_right _ _)).trans (le_max_left _ _)
  exact (blend_upper hu (le_max_left _ _) (le_max_right _ _)).trans (le_max_right _ _)

lemma scale_top : x.eval v u*z.real ≤ (z • x : Face).upper.real := by
  simpa only [eval_smul,mul_comm] using top (z • x) hv hu

lemma product :
    eval (x.dot y) v u ≤ x.eval v u * y.eval v u +
      (weight v*(x.covV y).real + weight u*(x.covU y).real) := by
  have hh : blend u x.rowL.real x.rowR.real * blend u y.rowL.real y.rowR.real ≤
      (x.covV y).real := by
    apply max_blend hu
    · simp only [covV,Exact.real_max,Exact.real_mul]
      exact le_max_of_le_left (le_max_left _ _)
    · simp [covV]
    simp only [covV,Exact.real_max,Exact.real_mul]
    exact le_max_of_le_left (le_max_right _ _)
  have hl : blend v (x.colL.real*y.colL.real) (x.colR.real*y.colR.real) ≤ (x.covU y).real := by
    simp only [covU,Exact.real_max,Exact.real_mul]
    exact blend_upper hv (le_max_left _ _) (le_max_right _ _)
  have he := add_le_add (mul_le_mul_of_nonneg_left hh (weight_pos hv))
    (mul_le_mul_of_nonneg_left hl (weight_pos hu))
  apply le_trans _ (add_le_add le_rfl he)
  apply le_of_eq
  simp only [dot,eval,Corners.zip,Exact.real_mul,
    rowL,rowR,colL,colR,Exact.real_sub,weight,blend]
  ring

end
end Face

structure Patch where
  price : Face
  rows : Exact
  cols : Exact
  err : Exact


namespace Patch
variable (P Q : Patch)

def flat (x : Face) : Patch := ⟨x,0,0,0⟩
instance : Add Patch := ⟨fun x y =>
  ⟨x.price+y.price,x.rows+y.rows,x.cols+y.cols,x.err+y.err⟩⟩
instance : SMul Exact Patch := ⟨fun k x =>
  ⟨k • x.price,k*x.rows,k*x.cols,k*x.err⟩⟩

def byLength (w : Face) : Patch :=
  ⟨w.dot P.price,(P.rows • w : Face).upper+w.covV P.price,
    (P.cols • w : Face).upper+w.covU P.price,(P.err • w : Face).upper⟩

noncomputable section
def eval (v u : ℝ) :=
  P.price.eval v u - (weight v*P.rows.real + weight u*P.cols.real + P.err.real)

@[simp] lemma eval_flat (x v u) : (flat x).eval v u = x.eval v u := by simp [eval,flat]

@[simp] lemma eval_add (v u) :
    (P+Q).eval v u = P.eval v u + Q.eval v u := by
  change eval ⟨_,_,_,_⟩ _ _ = _
  simp [eval]; ring

@[simp] lemma eval_smul (k : Exact) (v u) :
    (k • P).eval v u = k.real*P.eval v u := by
  change eval ⟨_,_,_,_⟩ _ _ = _
  simp [eval]; ring

lemma eval_length (w : Face) {v u} (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    (P.byLength w).eval v u ≤ w.eval v u*P.eval v u := by
  have h₁ := mul_le_mul_of_nonneg_left (w.scale_top P.rows hv hu) (weight_pos hv)
  have h₂ := mul_le_mul_of_nonneg_left (w.scale_top P.cols hv hu) (weight_pos hu)
  simp only [eval,byLength,Exact.real_add]
  linarith only [h₁,h₂,w.scale_top P.err hv hu,w.product P.price hv hu]

@[fun_prop] lemma continuous (v) : Continuous (P.eval v) := by
  unfold eval weight Face.eval; fun_prop

end
end Patch
end Shannon
