module

public import Shannon.WaveBoard

@[expose] public section

/-!
# A ternary square interleaved with two ordered positions

Separate the corner 22, the four neighbors with a single 2,
and the two diagonals of the binary square. Read one ordered
position on both diagonals. The other is used to interleave them
with the four neighbors.
-/

noncomputable section
namespace Shannon.Axial.Wave
open Tensor Target Region
open scoped NNReal

variable {T : Graph} {V : Global T} {a b c d : ℝ}

namespace Square

private abbrev Site := Fin 3 × Fin 3
private abbrev Bit := Fin 2

private def board (a b c d : ℝ) : Host Site :=
  ⟨fun p q r => C3 p.1 q.1 r.1 ∧ C3 p.2 q.2 r.2,
   fun p => ![a, a, b] p.1 * ![c, c, d] p.2⟩

private def cell (p : Site) : Fin 4 :=
  ![![1, 0, 2], ![0, 1, 2], ![2, 2, 3]] p.1 p.2

private def allowed (i j k : Fin 4) : Bool :=
  if i == 3 || j == 3 || k == 3 then (i == 3 && j == 3 && k == 3) ||
    !((i == 3 && j == 3) || (j == 3 && k == 3) || (k == 3 && i == 3))
  else (i == j && j == k) || (i != j && j != k && k != i) ||
    (i == 2 && j == 2) || (j == 2 && k == 2) || (k == 2 && i == 2)

private lemma projects :
    ∀ p q r : Site, C3 p.1 q.1 r.1 ∧ C3 p.2 q.2 r.2 →
      allowed (cell p) (cell q) (cell r) := by
  unfold C3
  decide +kernel

private def sites (a b c d : ℝ) : Pattern (board a b c d) Site where
  part i p := i = p
  reads p q r := decide (p.1 + q.1 + r.1 = 0 ∧ p.2 + q.2 + r.2 = 0)
  test := by
    rintro _ _ _ _ _ _ rfl rfl rfl h
    exact decide_eq_true h

private def charge (a b c d : ℝ) :=
  ![2 * (a * c), 2 * (a * c), 2 * (a * d + b * c), b * d]

private lemma cells (V : Global T) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (i : Fin 4) :
    Has V (board a b c d) (fun p => cell p = i) (charge a b c d i) := by
  have leaf (p : Site) : (sites a b c d).Priced V [p] ((board a b c d).w p) := by
    refine Pattern.leaf _ _ (point (x := p) rfl ?_ rfl)
    rcases p with ⟨x, y⟩
    exact mul_pos (by fin_cases x <;> assumption) (by fin_cases y <;> assumption)
  have combine {l : List Site} {x : ℝ} (g : (sites a b c d).Priced V l x)
      {j : Fin 4} (e : ∀ p ∈ l, cell p = j) :
      Has V (board a b c d) (fun p => cell p = j) x := by
    refine Has.weaken g ?_
    rintro _ ⟨p, hp, rfl⟩
    exact e p hp
  fin_cases i
  · simpa [board, charge, two_mul] using
      combine ((leaf (0, 1)).join (leaf (1, 0)) false rfl) (j := 0) (by decide)
  · simpa [board, charge, two_mul] using
      combine ((leaf (0, 0)).join (leaf (1, 1)) false rfl) (j := 1) (by decide)
  · simpa [board, charge, two_mul] using combine
      (((leaf (0, 2)).join (leaf (2, 0)) false rfl).join
        ((leaf (1, 2)).join (leaf (2, 1)) false rfl) false rfl) (j := 2) (by decide)
  · exact point (x := (2, 2)) rfl (mul_pos hb hd) rfl

private abbrev Label := Fin 4 × Bit × Bit

private def bit (x : Contact V) : Host Bit := ⟨S2, ![x.x, x.y]⟩

private def table (a b c d : ℝ) (x y : Contact V) :
    Pattern (prod (board a b c d) (prod (bit x) (bit y))) Label where
  part i p := cell p.1 = i.1 ∧ p.2 = i.2
  reads i j k := allowed i.1 j.1 k.1 &&
    (i.2.1.val + j.2.1.val + k.2.1.val != 2) && (i.2.2.val + j.2.2.val + k.2.2.val != 2)
  test := by
    intro i j k p q r u v w t
    simp only [Bool.and_eq_true, bne_iff_ne, ← u.1, ← v.1, ← w.1, ← u.2, ← v.2, ← w.2]
    exact ⟨⟨projects _ _ _ t.1, t.2.1⟩, t.2.2⟩

private lemma close (x y : Contact V) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {l : List Label} {r : ℝ} (e : (table a b c d x y).Priced V l r) :
    r ≤ K V a a b * K V c c d := by
  let G := ternary.graph ![a, a, b] ⟨0, ha⟩
  let H := ternary.graph ![c, c, d] ⟨0, hc⟩
  let B (t : Contact V) := ordered.graph ![t.x, t.y] ⟨0, t.xp⟩
  let X := Signed.product (B x) (B y)
  have unit (t : Contact V) : V.val (B t) = 1 :=
    (ordered.eq V ⟨0, t.xp⟩).symm.trans t.unit
  have g : V.val X = 1 := by
    rw [V.multiply (B x) (B y) X rfl, unit, unit, one_mul]
  rw [K, K, ternary.eq V ⟨0, ha⟩, ternary.eq V ⟨0, hc⟩, ← V.multiply G H (Signed.product G H) rfl,
    ← mul_one (V.val _), ← g, ← V.multiply _ X (Signed.product (Signed.product G H) X) rfl]
  refine Has.bound e _ id (fun _ _ _ _ _ _ h => h) ?_
  rintro ⟨⟨i, j⟩, u, v⟩ _
  have f (t : Contact V) (i : Bit) : 0 ≤ ![t.x, t.y] i := by
    fin_cases i
    · exact t.xp.le
    · exact t.yp.le
  have fa : 0 ≤ ![a, a, b] i := by fin_cases i <;> simp [ha.le, hb.le]
  have fc : 0 ≤ ![c, c, d] j := by fin_cases j <;> simp [hc.le, hd.le]
  change ((((![a, a, b] i).toNNReal * (![c, c, d] j).toNNReal) *
    ((![x.x, x.y] u).toNNReal * (![y.x, y.y] v).toNNReal) : ℝ≥0) : ℝ) = _
  simp only [NNReal.coe_mul, Real.coe_toNNReal _ (f _ _), Real.coe_toNNReal _ fa,
    Real.coe_toNNReal _ fc]
  rfl

private lemma squareLeaf (x y : Contact V) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (i : Fin 4) (u v : Bit) :
    (table a b c d x y).Priced V [(i, u, v)]
      (charge a b c d i * (![x.x, x.y] u * ![y.x, y.y] v)) := by
  have px : 0 < ![x.x, x.y] u := by fin_cases u; exact x.xp; exact x.yp
  have py : 0 < ![y.x, y.y] v := by fin_cases v; exact y.xp; exact y.yp
  have H : Has V (prod (bit x) (bit y)) (fun w => w = (u, v)) (![x.x, x.y] u * ![y.x, y.y] v) :=
    point (x := (u, v)) rfl (mul_pos px py) rfl
  exact Pattern.leaf _ _ ((cells V ha hb hc hd i).product H)

end Square
open Square

/-- Interleave one private ordered position with a common pivot. -/
def sunpairPrice (V : Global T) (a b c d x y X Y : ℝ) :=
  let h := a * c
  let s := a * d + b * c
  let u := S V (S V (S V (s + h * x * y * Y) (h * x + h * y * Y)) (h + h * x * Y)) (h * Y)
  S V (2 * u * X) (b * d)

theorem sunpair (x y : Contact V) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    sunpairPrice V a b c d x.v y.v x.y y.y ≤ K V a a b * K V c c d := by
  have leaf := squareLeaf x y ha hb hc hd
  have free (i : Fin 4) (u : Bit) :
      (table a b c d x y).Priced V [(i, u, 0), (i, u, 1)] (charge a b c d i * ![x.x, x.y] u) := by
    have h := (leaf i u 0).join (leaf i u 1) true (by fin_cases i <;> fin_cases u <;> rfl)
    have h₀ : 0 < ![x.x, x.y] u := by fin_cases u; exact x.xp; exact x.yp
    have hr := mul_pos (Has.pos (cells V ha hb hc hd i)) h₀
    change Has _ _ _ (S V (_ * (_ * y.x)) (_ * (_ * y.y))) at h
    rw [← mul_assoc, ← mul_assoc, scale V hr.le, y.unit, mul_one] at h
    exact h
  have q₀ := (free 2 1).join (leaf 1 0 0) false rfl
  have q₁ := (free 0 0).join (leaf 1 1 0) false rfl
  have q₂ := (free 0 1).join (leaf 1 0 1) false rfl
  have q₃ := leaf 1 1 1
  have corner := (free 3 0).join (free 3 1) true rfl
  change (table a b c d x y).Priced V _ (S V (b * d * x.x) (b * d * x.y)) at corner
  rw [scale V (mul_pos hb hd).le, x.unit, mul_one] at corner
  have g := close x y ha hb hc hd
    ((((q₀.join q₁ true rfl).join q₂ true rfl).join q₃ true rfl).join corner true rfl)
  have norm (t : Contact V) : t.x = t.v * t.y := (div_mul_cancel₀ t.x t.yp.ne').symm
  simp [charge, norm] at g
  refine le_trans (le_of_eq ?_) g
  dsimp only [sunpairPrice]
  have hr := mul_pos (show (0 : ℝ) < 2 by norm_num) x.yp
  rw [mul_right_comm 2 _ x.y, ← scale V hr.le, ← scale V hr.le, ← scale V hr.le]
  repeat' first | apply congrArg₂ (S V) | ring1

end Shannon.Axial.Wave
