module

public import F5Four.Basic
public import Mathlib.Tactic.FinCases

/-!
# The six-dimensional norm graph

Take finite differences in progression order. The third difference
detects the cubic step. Once that vanishes the difference of opposite
sums detects the quadratic step. We keep the translating tag explicit.
-/

@[expose] public section
noncomputable section
namespace Shannon.Four

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev K := F × F × F
abbrev Plane := F × F

/-- Norm in the basis 1, T, T² with T³ + T + 1 = 0. -/
def C (x : K) : F :=
  let a := x.1
  let b := x.2.1
  let c := x.2.2
  a^3 - 2*a^2*c + a*b^2 + 3*a*b*c + a*c^2 - b^3 - b*c^2 + c^3

def Q (y : Plane) : F := y.1^2 - 2*y.2^2

def tag (x : K) (y : Plane) (e : F) := C x + Q y + e

lemma C_zero : ∀ x : K, C x = 0 ↔ x = 0 := by decide +kernel

lemma Q_zero : ∀ y : Plane, Q y = 0 ↔ y = 0 := by decide

def third (a b c d : F) : F := c - a + 3*(b - d)
def gap (a b c d : F) : F := a + c - b - d

lemma Line.third_eq {a b c d : F} (l : Line a b c d) : third a b c d = 0 := by
  rw [l.2, l.1, third]; ring

lemma Line.gap_eq {a b c d : F} (l : Line a b c d) : gap a b c d = 0 := by
  rw [l.2, l.1, gap]; ring

lemma Line.cubic {a b c d : K} (l : Line a b c d) :
    third (C a) (C b) (C c) (C d) = C (b - a) := by
  trans 6 * C (b - a)
  · rw [l.2, l.1]
    simp only [third, C, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [show (6 : F) = 1 by decide, one_mul]

lemma Line.quadratic {a b c d : Plane} (l : Line a b c d) :
    third (Q a) (Q b) (Q c) (Q d) = 0 ∧ gap (Q a) (Q b) (Q c) (Q d) = 4 * Q (b - a) := by
  rw [l.2, l.1]
  simp only [third, gap, Q, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  constructor <;> ring

variable {x x' x'' x''' : K} {y y' y'' y''' : Plane} {a b c d : F}

lemma step_cubic (hx : Line x x' x'' x''') (hy : Line y y' y'' y''')
    (hz : Line (tag x y a) (tag x' y' b) (tag x'' y'' c) (tag x''' y''' d)) :
    C (x' - x) + third a b c d = 0 := by
  rw [← hx.cubic]
  calc
    _ = third (tag x y a) (tag x' y' b) (tag x'' y'' c) (tag x''' y''' d) -
        third (Q y) (Q y') (Q y'') (Q y''') := by unfold tag third; ring
    _ = 0 := by rw [hz.third_eq, hy.quadratic.1, sub_zero]

lemma step_quadratic (hy : Line y y' y'' y''')
    (hz : Line (tag x y a) (tag x y' b) (tag x y'' c) (tag x y''' d)) :
    4 * Q (y' - y) + gap a b c d = 0 := by
  rw [← hy.quadratic.2, ← hz.gap_eq]
  unfold tag gap
  ring

lemma Line.const {G : Type} [AddCommGroup G] {a b c d : G} (l : Line a b c d) (h : b - a = 0) :
    a = b ∧ a = c ∧ a = d := by
  have e := (sub_eq_zero.mp h).symm
  rw [l.2, l.1, h, e]
  simp

lemma site_const (hx : Line x x' x'' x''') (hy : Line y y' y'' y''')
    (hz : Line (tag x y a) (tag x' y' a) (tag x'' y'' a) (tag x''' y''' a)) :
    x = x' ∧ y = y' := by
  have e := step_cubic hx hy hz
  rw [(line_self a).third_eq, add_zero, C_zero] at e
  obtain ⟨rfl, rfl, rfl⟩ := hx.const e
  have t := step_quadratic hy hz
  rw [(line_self a).gap_eq, add_zero] at t
  exact ⟨rfl, (hy.const ((Q_zero _).mp ((mul_eq_zero.mp t).resolve_left (by decide)))).1⟩

def graphWord (p : K × Plane) : Word 6 :=
  ![p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2, tag p.1 p.2 0]

lemma graph_code : Code graphWord := by
  have pair (a b c d : K × Plane) (l : Line (graphWord a) (graphWord b)
      (graphWord c) (graphWord d)) : a = b := by
    have h : Line a.1 b.1 c.1 d.1 :=
      ⟨Prod.ext (l.apply 0).1 (Prod.ext (l.apply 1).1 (l.apply 2).1),
       Prod.ext (l.apply 0).2 (Prod.ext (l.apply 1).2 (l.apply 2).2)⟩
    have g : Line a.2 b.2 c.2 d.2 :=
      ⟨Prod.ext (l.apply 3).1 (l.apply 4).1, Prod.ext (l.apply 3).2 (l.apply 4).2⟩
    have t := site_const h g (a := 0) (l.apply 5)
    exact Prod.ext t.1 t.2
  have inj : Function.Injective graphWord := fun a b e =>
    pair a b b b (by rw [e]; exact line_self _)
  intro a b c d l
  have e := pair a b c d l
  have t := l.const (by rw [e, sub_self])
  exact ⟨e, inj t.2.1, inj t.2.2⟩

theorem graph : FourAPFree normGraph ∧ normGraph.ncard = 3125 := by
  have h : normGraph = Set.range graphWord := by
    ext z
    constructor
    · intro e
      refine ⟨((z 0, z 1, z 2), z 3, z 4), ?_⟩
      funext i
      fin_cases i <;> first | rfl | exact (add_zero _).trans e.symm
    rintro ⟨p, rfl⟩
    exact add_zero _
  rw [h, Set.ncard_range_of_injective graph_code.inj]
  exact ⟨graph_code.free, by norm_num [Nat.card_eq_fintype_card, K, Plane, F, ZMod.card]⟩

theorem graph_six : 3125 ≤ r4 6 := graph.2 ▸ free_le graph.1

theorem graph_powers (m : ℕ) : 3125^m ≤ r4 (6*m) := by
  induction m with
  | zero => simpa using one_le 0
  | succ m h =>
    rw [pow_succ, Nat.mul_succ]
    exact (Nat.mul_le_mul h graph_six).trans (mul_le _ _)

lemma benchmark_pow : ((5 : ℝ) ^ (5/6 : ℝ)) ^ 6 = 3125 := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num [show (5/6 : ℝ) * 6 = (5 : ℕ) by norm_num, Real.rpow_natCast]

theorem benchmark :
    3.82362245665865006928133242542674692994516935672594 < (5 : ℝ) ^ (5/6 : ℝ) ∧
    (5 : ℝ) ^ (5/6 : ℝ) ≤ theta54 := by
  constructor
  · apply lt_of_pow_lt_pow_left₀ 6 (by positivity)
    rw [benchmark_pow]
    norm_num
  · apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) theta_pos.le
    rw [benchmark_pow]
    exact le_trans (by exact_mod_cast graph_six)
      (card_le 6)

theorem improvement : (5 : ℝ) ^ (5/6 : ℝ) < 3.8487917777767849051269231725 := by
  apply lt_of_pow_lt_pow_left₀ 6 (by norm_num)
  rw [benchmark_pow]
  norm_num

end Shannon.Four
