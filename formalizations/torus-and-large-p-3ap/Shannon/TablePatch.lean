module

public import Shannon.Surface

@[expose] public section

/-! # Means and product means over a cell -/

namespace Shannon
open Set Exact

namespace Corners
def zip4 {α β γ δ ε : Type} (f : α → β → γ → δ → ε)
    (x : Corners α) (y : Corners β) (z : Corners γ) (w : Corners δ) : Corners ε :=
  ⟨f x.a y.a z.a w.a, f x.b y.b z.b w.b, f x.c y.c z.c w.c, f x.d y.d z.d w.d⟩

@[simp] lemma get_zip4 {α β γ δ ε : Type} (f : α → β → γ → δ → ε)
    (x : Corners α) (y : Corners β) (z : Corners γ) (w : Corners δ) (i j) :
    (zip4 f x y z w).get i j = f (x.get i j) (y.get i j) (z.get i j) (w.get i j) := by
  cases i <;> cases j <;> rfl
end Corners

namespace Table
variable (T U : Table) (k j : Exact) (x x' y y' : Face)

def toll := k/(4*natural T.n^2)
def singleCurve : Curves := ⟨k,0,T.toll k⟩
def pairCurve : Curves := ⟨k+845/1000,j+845/1000,T.toll k+U.toll j⟩

def singlePatch :=
  (T.singleCurve k).estimate x x' (Face.const 0) (Face.const 0)
    (Corners.zip T.average x x')

def pairPatch (n : ℕ) :=
  (T.pairCurve U k j).estimate x x' y y'
    (Corners.zip4 (fun a b c d => Grid.product T U k j a b c d n) x x' y y')

lemma real_toll : (T.toll k).real = T.spline.tolerance k.real := by
  simp [toll,Spline.tolerance,spline]

namespace Smooth
variable {T U k j x x' y y'} (h : T.Smooth k) (g : U.Smooth j)
include h

lemma single_curve : (T.singleCurve k).For (fun a _ => T.spline.val a) := by
  refine ⟨h.pos,by simp [singleCurve],T.spline.continuous.comp continuous_fst,?_⟩
  intro v hv a b c d ha hb _ _
  have hh := h.cur.bound h.inc h.pos hv ha hb
  simp only [singleCurve,Exact.real_lit,Nat.cast_zero,zero_mul,add_zero,real_toll,weight]
  unfold defect spread at hh
  linarith only [hh]

variable {v u : ℝ}

theorem single_patch (hx : (Face.const (-1/2)).lt x) (hx' : (Face.const (-1/2)).lt x')
    (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    (T.singlePatch k x x').eval v u ≤ mean (fun t => T.spline.val (x.point x' v u t)) := by
  have ht : (Face.const (-1/2)).lt (Face.const 0) = true := by decide +kernel
  apply h.single_curve.bound hx hx' ht ht _ hv hu
  intro i j
  simp only [Corners.get_zip,h.toValid.average,Spline.mean_val]
  exact le_rfl

include g

lemma pair_curve (ht : T.spline.v T.spline.n ≤ 1) (hg : U.spline.v U.spline.n ≤ 1) :
    (T.pairCurve U k j).For (fun a b => T.spline.val a*U.spline.val b) := by
  refine ⟨?_,?_,(T.spline.continuous.comp continuous_fst).mul
    (U.spline.continuous.comp continuous_snd),?_⟩
  · simp [pairCurve]; linarith [h.pos]
  · simp [pairCurve]; linarith [g.pos]
  intro v hv a b c d ha hb hc hd
  refine (h.product_chord g ht hg hv ha hb hc hd).trans_eq ?_
  simp only [pairCurve,Exact.real_add,Exact.real_div,Exact.real_lit,real_toll,weight,spread]
  push_cast; ring

theorem pair_patch (ht : T.spline.v T.spline.n ≤ 1) (hg : U.spline.v U.spline.n ≤ 1)
    {n} (hn : 0 < n) (hx : (Face.const (-1/2)).lt x) (hx' : (Face.const (-1/2)).lt x')
    (hy : (Face.const (-1/2)).lt y) (hy' : (Face.const (-1/2)).lt y')
    (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    (T.pairPatch U k j x x' y y' n).eval v u ≤
      mean (fun t => T.spline.val (x.point x' v u t)*U.spline.val (y.point y' v u t)) := by
  apply (h.pair_curve g ht hg).bound hx hx' hy hy' _ hv hu
  intro i j
  rw [Corners.get_zip4]
  exact Grid.bound h g hn (x.above hx i j).le (x'.above hx' i j).le
    (y.above hy i j).le (y'.above hy' i j).le

end Smooth
end Table
end Shannon
