module

public import Shannon.WebSelector

@[expose] public section

/-!
# Rational interval evaluation for the selector terms

An ordered pair is between its left weight and the sum. The square roots
in these selectors are all at most eight at the specified input bounds.
-/
namespace Shannon.Web.Interval
open Tensor (Global)
open Target Selector CapFull

abbrev Band := ℚ × ℚ

def Holds (x : ℝ) (b : Band) : Prop :=
  0 ≤ (b.1 : ℝ) ∧ (b.1 : ℝ) ≤ x ∧ x ≤ (b.2 : ℝ)

def add (u v : Band) : Band := (u.1+v.1,u.2+v.2)
def mul (u v : Band) : Band := (u.1*v.1,u.2*v.2)
def ord (u v : Band) : Band := (u.1,u.2+v.2)
def root (u : Band) : Band := (0,if u.2 ≤ 64 then 8 else u.2)

variable {x y : ℝ} {u v : Band} {V : Global cap}

theorem Holds.nonneg (h : Holds x u) : 0 ≤ x := h.1.trans h.2.1

theorem Holds.add (a : Holds x u) (b : Holds y v) : Holds (x+y) (add u v) := by
  simp only [Holds,Interval.add,Rat.cast_add]
  exact ⟨add_nonneg a.1 b.1,add_le_add a.2.1 b.2.1,add_le_add a.2.2 b.2.2⟩

theorem Holds.mul (a : Holds x u) (b : Holds y v) : Holds (x*y) (mul u v) := by
  simp only [Holds,Interval.mul,Rat.cast_mul]
  exact ⟨mul_nonneg a.1 b.1,mul_le_mul a.2.1 b.2.1 b.1 a.nonneg,
    mul_le_mul a.2.2 b.2.2 b.nonneg (a.nonneg.trans a.2.2)⟩

theorem Holds.ord (a : Holds x u) (b : Holds y v) : Holds (S V x y) (ord u v) := by
  have h := ordered.upper V (w := ![x,y]) (by intro i; fin_cases i <;> simp [a.nonneg,b.nonneg])
  simp only [Holds,Interval.ord,Rat.cast_add]
  refine ⟨a.1,a.2.1.trans (ordered.lower V ![x,y] 0),?_⟩
  exact le_trans (by simpa [S,Fin.sum_univ_two] using h) (add_le_add a.2.2 b.2.2)

theorem Holds.root (a : Holds x u) : Holds (Real.sqrt x) (root u) := by
  simp only [Holds,Interval.root,Rat.cast_zero]
  refine ⟨le_rfl,Real.sqrt_nonneg _,?_⟩
  split
  next h =>
    norm_num
    have h' : (u.2:ℝ) ≤ 64 := by exact_mod_cast h
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [a.2.2]⟩)
  next h =>
    have h' : 64 < (u.2:ℝ) := by exact_mod_cast lt_of_not_ge h
    exact Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith [a.2.2]⟩

def estimate (f : Fin 5 → Band) : Term → Band
  | .slot i => f i
  | .lit r => if 0 < r then (r,r) else (1,1)
  | .prod a b => mul (estimate f a) (estimate f b)
  | .sum _ a b => add (estimate f a) (estimate f b)
  | .ordered _ a b => ord (estimate f a) (estimate f b)
  | .root a => root (estimate f a)

theorem sound {f : Fin 5 → Band} {σ : Fin 5 → ℝ} (h : ∀ i, Holds (σ i) (f i))
    (t : Term) : Holds (t.eval V σ) (estimate f t) := by
  induction t with
  | slot i => exact h i
  | lit r =>
    rw [Term.eval,estimate]
    split
    next hr => exact ⟨(Rat.cast_pos.mpr hr).le,le_rfl,le_rfl⟩
    next => norm_num [Holds]
  | prod _ _ a b => exact a.mul b
  | sum _ _ _ a b => exact a.add b
  | ordered _ _ _ a b => exact a.ord b
  | root _ a => exact a.root

def params : Role → Band × Band × ℚ
  | .H => ((1,11),(0,1/4),37)
  | .I => ((1,11),(0,1/4),43)
  | .T => ((12,49),(12,55),210)
  | .W => ((12,222),(12,234),740)
  | .B => ((12,222),(0,1/4),780)
  | .C => ((12,752),(12,792),2900)
  | .O => ((12,752),(0,1/4),2900)
  | .D => ((12,2912),(12,2912),11500)

def ranges (a : Role) : Fin 5 → Band :=
  ![(0,1/4),(params a).1,(params a).2.1,(1,1),(1,1)]

def result (a : Role) := estimate (ranges a) (program a (fun _ => 0))

set_option maxHeartbeats 3000000 in
theorem endpoints (a : Role) : 1 ≤ (result a).1 ∧ (result a).2 ≤ (params a).2.2 := by
  cases a <;> decide +kernel

theorem program_box (a : Role) (σ : Fin 5 → ℝ) (h : ∀ j, Holds (σ j) (ranges a j)) :
    Holds ((program a (fun _ => 0)).eval V σ) (1,(params a).2.2) := by
  have b := sound (V := V) h (program a (fun _ => 0))
  have e := endpoints a
  exact ⟨by norm_num,(Rat.cast_le.mpr e.1).trans b.2.1,b.2.2.trans (Rat.cast_le.mpr e.2)⟩

end Shannon.Web.Interval
