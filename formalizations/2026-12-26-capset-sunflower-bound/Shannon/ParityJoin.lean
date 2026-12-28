module

public import Shannon.ParityUnion

@[expose] public section

/-!
# Splitting an even support into two blocks

Use the two nonempty parity classes on each block and the two empty
words. An auxiliary ordered position allows us to use both copies of
the even-absent and absent-even cells. Its full price is paid once.
-/

noncomputable section
namespace Shannon.Parity.Join
open Tensor Target Region Axial
open scoped NNReal

variable {T : Graph} {V : Global T} {D : Board} {J L : Mask}

private abbrev Tag := Fin 6
private def left : Tag → Digit := ![1,2,2,2,0,0]
private def right : Tag → Digit := ![1,0,2,0,2,2]
private def aux : Tag → Fin 2 := ![0,0,1,1,0,1]

private abbrev space (D : Board) (J L : Mask) (t : ℝ) :=
  prod (prod (arena D J) (arena D L)) (factor (Binary.sun t))

private def valid (i j k : Tag) :=
  Ak 2 (left i) (left j) (left k) ∧ Ak 2 (right i) (right j) (right k) ∧
    S2 (aux i) (aux j) (aux k)

private instance (i j k : Tag) : Decidable (valid i j k) := by
  unfold valid Ak S2
  infer_instance

private def cut (D : Board) (J L : Mask) (t : ℝ) : Pattern (space D J L t) Tag where
  part i w := (part D J (left i) w.1.1 ∧ part D L (right i) w.1.2) ∧ w.2 = aux i
  reads i j k := decide (valid i j k)
  test := by
    rintro i j k x y z ⟨⟨xi,xj⟩,xt⟩ ⟨⟨yi,yj⟩,yt⟩ ⟨⟨zi,zj⟩,zt⟩ ⟨⟨r,s⟩,a⟩
    apply decide_eq_true
    rw [xt,yt,zt] at a
    exact ⟨signs xi yi zi r,signs xj yj zj s,a⟩

private lemma vertex {t a b : ℝ} (ht : 0 < t) (i : Tag)
    (X : Price V D J (left i) a) (Y : Price V D L (right i) b) :
    (cut D J L t).Priced V [i] (a*b*(if aux i = 0 then t else 1)) := by
  have H : Has V (factor (Binary.sun t)) (fun k => k = aux i)
      (if aux i = 0 then t else 1) := by
    refine point (x := aux i) rfl ?_ ?_
    · split <;> positivity
    · by_cases hi : aux i = 0 <;> simp [factor,Binary.sun,Weighted.sun,hi,Real.coe_toNNReal _ ht.le]
  exact (cut D J L t).leaf i ((X.product Y).product H)

def value (V : Global T) (u : Axial.Contact V) (x a y b : ℝ) :=
  u.y * S V (S V (u.v*(x*y)) (S V (u.v*a+a*b) (a+u.v*b))) b

theorem price (h : Disjoint J L) (u : Axial.Contact V) {x a y b : ℝ}
    (X : Price V D J 1 x) (A : Price V D J 2 a)
    (Y : Price V D L 1 y) (B : Price V D L 2 b) :
    Price V D (J ∪ L) 2 (value V u x a y b) := by
  have p := center V D J
  have q := center V D L
  have l₀ := vertex u.vp 0 X Y
  have l₁ := vertex u.vp 1 A q
  have l₂ := vertex u.vp 2 A B
  have l₃ := vertex u.vp 3 A q
  have l₄ := vertex u.vp 4 p B
  have l₅ := vertex u.vp 5 p B
  have d := l₁.join l₂ false rfl
  have e := l₃.join l₄ false rfl
  have g := d.join e true rfl
  have r := l₀.join g true rfl
  have w := r.join l₅ true rfl
  change (cut D J L u.v).Priced V _
    (S V (S V (x*y*u.v) (S V (a*1*u.v+a*b*1) (a*1*1+1*b*u.v))) (1*b*1)) at w
  simp only [one_mul,mul_one] at w
  apply stitch h
  have paid := Has.cancel (p := joinable D J L) (Binary.sun u.v) w
    (by
      rintro z ⟨i,_,⟨e,f⟩,_⟩
      refine ⟨left i,right i,e,f,?_⟩
      fin_cases i <;> decide)
    (fun z => ⟨refl D J _,refl D L _⟩)
    (fun z _ => (mul_pos (weight_pos D J z.1) (weight_pos D L z.2)).le)
  rw [show V.val (Binary.sun u.v) = 1/u.y from u.bill,div_div_eq_mul_div,div_one]
    at paid
  unfold value
  rw [mul_comm u.y,mul_comm u.v,mul_comm u.v a,mul_comm u.v b]
  exact paid

end Shannon.Parity.Join
