module

public import Shannon.InnerPrice

@[expose] public section

/-! # Computing products on an integer grid -/

namespace Shannon.Table
open Set Sample Exact

namespace Grid
variable (T U : Table) (k j x y a b : Exact) (n : ℕ) (hn : 0 < n)

def N := 1000000000000
def num (i : ℕ) :=
  Nat.add (Nat.mul (Nat.sub n i) (x.grid N)) (Nat.mul i (y.grid N))
def read (i : ℕ) :=
  Sample.read T (Nat.mul N n) (num x y n i) (Nat.mul_pos (by decide) hn)
def weights (i : ℕ) :=
  Weights.make T k (Nat.mul 4 (Nat.mul N n)) (read T x y n hn i)
    (read T x y n hn (Nat.add i 1)) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) hn))

def product :=
  if hn : 0 < n then
    ((total (fun i => (weights T k x y n hn i).price (weights U j a b n hn i)) n /
      natural n).down N (by decide))
  else 0

noncomputable section

def arg := coord N (x.grid N)
def part (i : ℕ) := blend (fraction i n).real (arg x) (arg y)

variable {n T U k j x y a b} (h : T.Smooth k) (u : U.Smooth j)

lemma below (hx : -0.5 ≤ x.real) : arg x ≤ x.real := grid_le _ _ (by decide) hx

lemma lower (x y : Exact) {i} (hi : i ≤ n) (hn : 0 < n) :
    -0.5 ≤ part x y n i :=
  by simpa [part,arg] using blend_le (in_unit hn hi) (coord_ge N (x.grid N)) (coord_ge N (y.grid N))

include h in
lemma point (x y : Exact) {i} (hi : i ≤ n) (hn : 0 < n) :
    At T (4*(N*n)) (read T x y n hn i) (part x y n i) := by
  have e : part x y n i = coord (N*n) (num x y n i) := by
    have h₁ : (0:ℝ) < N := by exact_mod_cast (by decide : 0 < N)
    have h₂ : (0:ℝ) < n := by exact_mod_cast hn
    rw [part,real_fraction]
    change blend ((i:ℝ)/n) (arg x) (arg y) = coord (N*n) ((n-i)*x.grid N+i*y.grid N)
    simp only [arg,coord,blend,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hi]
    field_simp; ring
  rw [e]; exact at_sample _ h.toValid

include h in
lemma weight_for (x y : Exact) {i} (hi : i < n) (hn : 0 < n) :
    Weights.For T k (weights T k x y n hn i) (part x y n i) (part x y n (i+1)) :=
  Weights.correct _ h (point h x y hi.le hn) (point h x y hi hn)

lemma val_pos (T : Table) {j} (h : T.Smooth j) (x) : 0 ≤ T.spline.val x := by
  refine le_trans ?_ (h.inc.bounds x).1
  change (0:ℝ) ≤ Table.num _; unfold Table.num; positivity

include h u
theorem bound (hn : 0 < n)
    (hx : -0.5 ≤ x.real) (hy : -0.5 ≤ y.real)
    (ha : -0.5 ≤ a.real) (hb : -0.5 ≤ b.real) :
    (product T U k j x y a b n).real ≤
      mean (fun t => T.spline.val (blend t x.real y.real) *
        U.spline.val (blend t a.real b.real)) := by
  let f (t : ℝ) := T.spline.val (blend t (arg x) (arg y)) * U.spline.val (blend t (arg a) (arg b))
  have hh : mean f ≤ mean (fun t => T.spline.val (blend t x.real y.real) *
        U.spline.val (blend t a.real b.real)) := by
    refine mean.mono (by unfold f; fun_prop) (by fun_prop) ?_
    intro t ht
    exact mul_le_mul (h.inc.mono (blend_le ht (below hx) (below hy)))
      (u.inc.mono (blend_le ht (below ha) (below hb))) (val_pos _ u _) (val_pos _ h _)
  rw [product,dite_eq_left hn]
  refine le_trans ((down_le _ _ _).trans (sum_bound (by unfold f; fun_prop) hn ?_)) hh
  intro i hi
  rw [(weight_for h _ _ hi hn).price (weight_for u _ _ hi hn)]
  simp only [f,blend_assoc]
  exact Spline.inner_le h.cur h.inc h.pos u.cur u.inc u.pos
    (lower _ _ hi.le hn) (lower _ _ hi hn) (lower _ _ hi.le hn) (lower _ _ hi hn)

end
end Grid
end Shannon.Table
