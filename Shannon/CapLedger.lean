module

public import Shannon.Sound

@[expose] public section

/-!
# Summing expressions that use different auxiliary prices

A row may use the five scalar columns of the existing ledger for any
five named auxiliary prices. The target and profile have the same meaning
throughout. Collect coefficients by name before bounding the residuals.
-/
namespace Shannon.CapLedger
open Ledger

structure Line where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  m : ℕ
  expr : Expr

def Line.scale (p : ℚ) (e : Line) : Line := {e with expr := Ledger.scale p e.expr}

noncomputable def Line.cost (h x : ℝ → ℝ) (T : ℝ) (y : ℕ → ℝ) (e : Line) :=
  value (prices h x T (y e.i) (y e.j) (y e.k) (y e.l) (y e.m)) e.expr

def Line.extra (e : Line) : Expr :=
  let s := summarize [e.expr]
  add (Ledger.scale s.u (unit e.i))
    (add (Ledger.scale s.m (unit e.j))
      (add (Ledger.scale s.z (unit e.k))
        (add (Ledger.scale s.plus (unit e.l)) (Ledger.scale s.minus (unit e.m)))))

def collect (es : List Line) := es.foldl (fun u e => add u e.extra) []

def norm (e : Expr) : ℚ := (e.map fun t => |t.2|).sum

/-- Charge unresolved scalar coefficients at the uniform price bound. -/
def bits (es : List Line) : ℚ :=
  score (summarize (es.map Line.expr)) (40 * norm (collect es))

variable (h x : ℝ → ℝ) (T : ℝ) (y : ℕ → ℝ)

theorem scaled {e : Line} (le : e.cost h x T y ≤ 0) {p : ℚ} (hp : 0 ≤ p) :
    (e.scale p).cost h x T y ≤ 0 := by
  unfold Line.scale Line.cost
  rw [value_scale]
  exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hp) le

private theorem one (e : Line) :
    e.cost h x T y = value (prices h x T 0 0 0 0 0) e.expr + value y e.extra := by
  have h₁ := summary_eq h x T (y e.i) (y e.j) (y e.k) (y e.l) (y e.m) [e.expr]
  have h₂ := summary_eq h x T 0 0 0 0 0 [e.expr]
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h₁ h₂
  unfold Line.cost
  rw [← h₁,← h₂,eval,eval]
  simp only [Line.extra,value_add,value_scale,value_unit]
  ring

private theorem merged (es : List Line) (a : Expr) :
    total (prices h x T 0 0 0 0 0) (es.map Line.expr) +
      value y (es.foldl (fun u e => add u e.extra) a) =
      value y a + (es.map (Line.cost h x T y)).sum := by
  induction es generalizing a with
  | nil => simp [total]
  | cons e es ih =>
    have t := ih (add a e.extra)
    rw [value_add] at t
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,total] at t ⊢
    linarith only [t,one h x T y e]

private theorem norm_bound (hy : ∀ i, |y i| ≤ 40) (e : Expr) :
    -(40 * (norm e:ℝ)) ≤ value y e := by
  induction e with
  | nil => simp [norm,value]
  | cons t ts ih =>
    have b := mul_le_mul_of_nonneg_left (hy t.1) (abs_nonneg (t.2:ℝ))
    rw [← abs_mul] at b
    have g := (abs_le.mp b).1
    simp only [norm,value,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_abs] at ih ⊢
    linarith only [ih,g]

theorem sum_nonpos (xs : List Line) (hxs : ∀ e ∈ xs, e.cost h x T y ≤ 0) :
    (xs.map (Line.cost h x T y)).sum ≤ 0 := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonpos (hxs e List.mem_cons_self)
      (ih (fun a ha => hxs a (List.mem_cons_of_mem _ ha)))

theorem sound (es : List Line) (P : ProfileInequalities h x) (hT : 0 ≤ T)
    (hy : ∀ i, |y i| ≤ 40) (valid : ∀ e ∈ es, e.cost h x T y ≤ 0) :
    (bits es : ℝ) ≤ T := by
  have hs := merged h x T y es []
  rw [← summary_eq,eval,show value y [] = 0 by simp [value],zero_add] at hs
  have hsum := hs.trans_le (sum_nonpos h x T y es valid)
  have hb := norm_bound y hy (collect es)
  unfold collect at hb
  apply score_le P hT
  unfold collect
  push_cast
  linarith only [hsum,hb]

end Shannon.CapLedger
