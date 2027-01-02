module

public import Shannon.Profiles
public import Shannon.Flow

/-!
# Expanding the parity comparisons

At each finite step the two binary forms are chosen independently.
A flow step uses four exact rational coefficients. Induction in the
closed set of attainable states justifies any interleaving of the two.
-/

@[expose] public section
namespace Shannon.Certificate
open Laurent

inductive Step
  | bit (input f g : ℕ)
  | flow (tick : ℕ)

structure Stage where
  delta : Poly
  y : Poly
  z : Poly

def two : Poly := .single (.rat 2 1)

def initial (c : Samples) (i j : ℕ) : Stage :=
  ⟨1, dot (form c false i) two two, dot (form c true j) 1 two⟩

def scale : ℕ := 10^6

/-- Clamp the parameter into the proved domain. -/
def tick (j : ℕ) := max 1 (min j scale)

def advance (c : Samples) (s : Stage) : Step → Stage
  | .bit i f g =>
    let a := d false i
    let b := e false i
    ⟨a • s.delta,
     dot (form c false f) (a • s.y + b • s.delta) (b • s.z),
     dot (form c false g) (a • s.z) (b • s.y)⟩
  | .flow j =>
    let n := tick j
    let k := 2*scale^2
    let u := Term.rat (scale^2 + n^2) k
    let v := Term.rat (scale^2 - n^2) k
    let b := Term.rat ((scale-n)^2) k
    ⟨Term.rat n scale • s.delta,
     u • s.y + v • s.z + (v * .inv 2) • s.delta,
     u • s.z + v • s.y + (b * .inv 2) • s.delta⟩

def parity (c : Samples) (i j k : ℕ) (steps : List Step) : Poly :=
  let s := steps.foldl (advance c) (initial c i j)
  let w := Term.var 1
  (Term.rat 3 1 * w * w * w * w) • dot (form c true k) s.delta s.y

noncomputable section

variable (c : Samples) (V : Valuation)
local notation "X" => point c V

def Stage.good (s : Stage) := Parity.State V (s.delta.eval X) (s.y.eval X) (s.z.eval X)

lemma initial_good (i j : ℕ) : (initial c i j).good c V := by
  apply (Parity.State.initial V).down (Poly.nonneg (point_pos c V) _)
    (Poly.nonneg (point_pos c V) _)
  · refine (dot_bound c V false i _ _).trans ?_
    simpa [price,two,Term.eval] using
      (V.B_gauge.scale (show (0:ℝ) ≤ 2 by norm_num) 1 1).le
  · refine (dot_bound c V true j _ _).trans ?_
    simp [price,two,Term.eval]

private lemma flow_good {s : Stage} (h : s.good c V) (j : ℕ) :
    (advance c s (.flow j)).good c V := by
  have h₁ : 0 < tick j := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have h₂ : tick j ≤ scale := max_le (by norm_num [scale]) (min_le_right _ _)
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  let d : ℝ := tick j / (scale:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have he : d ≤ 1 := (div_le_one hs).mpr (by exact_mod_cast h₂)
  have f := Parity.State.flow h hd he
  unfold Stage.good
  simp only [advance,Poly.eval_scale,Poly.eval_add,Term.eval,point,
    Nat.cast_add, Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (Nat.pow_le_pow_left h₂ 2),
    Nat.cast_sub h₂, Nat.cast_pow]
  dsimp only [d] at f
  have hl := V.lam_pos
  convert f using 1 <;> field_simp <;> ring

lemma advance_good {s : Stage} (h : s.good c V) (a : Step) :
    (advance c s a).good c V := by
  cases a with
  | flow j => exact flow_good c V h j
  | bit i f g =>
    have hx := point_pos c V
    have hw : V.B ((d false i).eval X) ((e false i).eval X) ≤ 1 := (contact c V false i).unit.le
    exact (Parity.State.step h (Term.nonneg hx _) (Term.nonneg hx _) hw).down
      (Poly.nonneg hx _) (Poly.nonneg hx _) (dot_bound c V false f _ _) (dot_bound c V false g _ _)

lemma run_good {s : Stage} (h : s.good c V) (steps : List Step) :
    (steps.foldl (advance c) s).good c V := by
  induction steps generalizing s with
  | nil => exact h
  | cons a l ih => exact ih (advance_good c V h a)

theorem parity_bound (i j k : ℕ) (steps : List Step) : (parity c i j k steps).eval X ≤ 1 := by
  let s := steps.foldl (advance c) (initial c i j)
  have hl := Parity.State.bound (run_good c V (initial_good c V i j) steps)
  have h : 3 * (dot (form c true k) s.delta s.y).eval X ≤ V.t^4 :=
    (mul_le_mul_of_nonneg_left (dot_bound c V true k _ _) (by norm_num : (0:ℝ) ≤ 3)).trans hl
  have ht := V.t_pos
  simp only [parity, Poly.eval_scale, Term.eval,point, Nat.cast_one,Nat.cast_ofNat,div_one]
  change 3 * V.t⁻¹ * V.t⁻¹ * V.t⁻¹ * V.t⁻¹ * (dot (form c true k) s.delta s.y).eval X ≤ 1
  field_simp
  linarith

end
end Shannon.Certificate
