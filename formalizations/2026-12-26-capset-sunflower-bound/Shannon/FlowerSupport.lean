module

public import Shannon.FlowerBook

@[expose] public section

/-!
# Quoting the supporting forms

A binary gate can also retain one input. A signed gate can retain either
binary face and can interchange the two arms. These options are useful
for products with missing letters, or with very disparate weights.
-/

namespace Shannon.Flower.Wide
open Tensor Target

namespace Book

variable (b : Book)

def slope (i : ℕ) := Quote.ratio (b.t i) ticks * b.inv (b.tx i)
def intercept (i : ℕ) := Quote.ratio (ticks-b.t i) ticks * b.inv (b.ty i)
def ax (i : ℕ) := Quote.ratio (b.s i).p ticks * b.inv (b.sx i)
def ay (i : ℕ) := Quote.ratio (b.s i).q ticks * b.inv (b.sy i)
def az (i : ℕ) := Quote.ratio (b.s i).r ticks * b.inv (b.sz i)

def sun (j : ℕ) (a c : Quote) :=
  if j = 0 then a else if j = 1 then c else
    b.slope (j-2)*a + b.intercept (j-2)*c

def form (i : ℕ) (a c d : Quote) :=
  if i%2 = 0 then b.sun (i/2) c a else
    b.ax (i/2)*a + b.ay (i/2)*c + b.az (i/2)*d

def tri (j : ℕ) (a c d : Quote) :=
  if j%2 = 0 then b.form (j/2) a c d else b.form (j/2) a d c

end Book

namespace Panel
noncomputable section

variable {b : Book} (M : Panel b)

lemma x (i : ℕ) : M.L (b.point (b.tx i)) (M.t i).x := by rw [← M.cx]; exact M.direct _
lemma y (i : ℕ) : M.L (b.point (b.ty i)) (M.t i).y := by rw [← M.cy]; exact M.direct _
lemma iy (i : ℕ) : M.L (b.inv (b.ty i)) (M.t i).y⁻¹ := by rw [← M.cy]; exact M.inverse _
lemma a (i : ℕ) : M.L (b.point (b.sx i)) (M.s i).x := by rw [← M.ca]; exact M.direct _
lemma c (i : ℕ) : M.L (b.point (b.sy i)) (M.s i).y := by rw [← M.cb]; exact M.direct _
lemma d (i : ℕ) : M.L (b.point (b.sz i)) (M.s i).z := by rw [← M.cc]; exact M.direct _

lemma slope (i : ℕ) : M.L (b.slope i) ((M.t i).p/(M.t i).x) := by
  rw [M.ht,← M.cx,div_eq_mul_inv]
  exact (Quote.Valid.ratio (show 0 < ticks by decide)).mul (M.inverse _)

lemma intercept (i : ℕ) : M.L (b.intercept i) ((1-(M.t i).p)/(M.t i).y) := by
  rw [M.ht,← total_binary,← M.cy,div_eq_mul_inv]
  exact (Quote.Valid.ratio (show 0 < ticks by decide)).mul (M.inverse _)

lemma ax (i : ℕ) : M.L (b.ax i) ((M.s i).p/(M.s i).x) := by
  rw [(M.hs i).1,← M.ca,div_eq_mul_inv]
  exact (Quote.Valid.ratio (show 0 < ticks by decide)).mul (M.inverse _)

lemma ay (i : ℕ) : M.L (b.ay i) ((M.s i).q/(M.s i).y) := by
  rw [(M.hs i).2.1,← M.cb,div_eq_mul_inv]
  exact (Quote.Valid.ratio (show 0 < ticks by decide)).mul (M.inverse _)

lemma az (i : ℕ) : M.L (b.az i) ((M.s i).r/(M.s i).z) := by
  rw [(M.hs i).2.2,← M.cc,div_eq_mul_inv]
  exact (Quote.Valid.ratio (show 0 < ticks by decide)).mul (M.inverse _)

lemma times {p q : Quote} {u v : ℝ} (hp : M.L p u) (hq : M.L q v) : M.L (p*q) (u*v) :=
  hp.mul hq

lemma plus {p q : Quote} {u v : ℝ} (hp : M.L p u) (hq : M.L q v) : M.L (p+q) (u+v) :=
  hp.add hq M.bounded

lemma sun {p q : Quote} {u v : ℝ} (j : ℕ) (hp : M.L p u) (hq : M.L q v) :
    M.L (b.sun j p q) (S M.V u v) := by
  have first : u ≤ S M.V u v := ordered.lower M.V ![_,_] 0
  unfold Book.sun
  split
  · exact hp.mono first
  split
  · exact hq.mono (Axial.second_le M.V _ _)
  refine (M.plus ((M.slope _).mul hp) ((M.intercept _).mul hq)).mono ?_
  rcases hq.nonneg.eq_or_lt with e|e
  · rw [← e,mul_zero,add_zero]
    refine le_trans ?_ (ordered.lower M.V ![u,0] 0)
    exact mul_le_of_le_one_left hp.nonneg ((div_le_one (M.t _).xp).mpr (M.t _).px)
  exact (M.t _).line hp.nonneg e

lemma face {T : Graph} (V : Global T) (u v w : ℝ) : S V v u ≤ A V u v w := by
  by_cases h : ∃ i, 0 < ![v,u] i
  · let f : Fin 2 → Fin 3 := ![1,0]
    have hx : ∃ i, 0 < ![u,v,w] i := by
      obtain ⟨i,hi⟩ := h
      fin_cases i
      · exact ⟨1,hi⟩
      · exact ⟨0,hi⟩
    rw [S,A,ordered.eq V h,signed.eq V hx]
    refine V.transport _ _ ⟨f,?_,?_⟩
    · change ∀ i j k : Fin 2, Ak 2 (f i) (f j) (f k) → S2 i j k
      unfold f Ak S2
      decide
    · intro i
      fin_cases i <;> rfl
  rw [S,Model.price,dite_eq_right h]
  exact signed.nonneg V _

lemma form {p q r : Quote} {u v w : ℝ} (i : ℕ) (hp : M.L p u) (hq : M.L q v)
    (hr : M.L r w) : M.L (b.form i p q r) (A M.V u v w) := by
  unfold Book.form
  split
  · exact (M.sun _ hq hp).mono (face _ _ _ _)
  let j := i / 2
  have qx := M.plus (M.times (M.ax j) hp) (M.times (M.ay j) hq)
  have H := Quote.Valid.mono (M.plus qx (M.times (M.az j) hr))
    ((M.s (i/2)).line hp.nonneg hq.nonneg hr.nonneg)
  exact H

lemma tri {p q r : Quote} {u v w : ℝ} (j : ℕ) (hp : M.L p u) (hq : M.L q v)
    (hr : M.L r w) : M.L (b.tri j p q r) (A M.V u v w) := by
  unfold Book.tri
  split
  · exact M.form _ hp hq hr
  rw [A_swap]
  exact M.form _ hp hr hq

end
end Panel
end Shannon.Flower.Wide
