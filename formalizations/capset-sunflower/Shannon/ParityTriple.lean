module

public import Shannon.ParityUnion

@[expose] public section

/-!
# Three auxiliary positions for a split even support

Take the even–empty, empty–even, odd–odd and even–even cells on
two disjoint blocks. Use three ordered positions to separate copies
of the cells. A digit 2 leaves an entire position free. Its price is
the value of the full ordered pair, and we impose no reading test
at that position. The two ordered positions used in the last gate
are paid there. The third has price one.
-/

noncomputable section
namespace Shannon.Parity.Triple
open Tensor Target Region Axial
open scoped NNReal

variable {T : Graph} {V : Global T} {D : Board} {J L : Mask}

private structure Slot where
  a : ℝ
  b : ℝ
  ap : 0 < a
  bp : 0 < b

private def Slot.graph (s : Slot) := ordered.graph ![s.a, s.b] ⟨0, s.ap⟩
private def Slot.cost (s : Slot) (V : Global T) (i : Digit) :=
  if i = 0 then s.a else if i = 1 then s.b else S V s.a s.b

private def permits (i : Digit) (j : Fin 2) := i = 2 ∨ i.val = j.val
private def ok (i j k : Digit) :=
  i = 2 ∨ j = 2 ∨ k = 2 ∨ i.val + j.val + k.val ≠ 2

private lemma ok_of {i j k : Digit} {x y z : Fin 2} (hx : permits i x)
    (hy : permits j y) (hz : permits k z) (h : S2 x y z) : ok i j k := by
  unfold permits at hx hy hz
  unfold ok S2 at *
  grind

private lemma Slot.full (s : Slot) (V : Global T) : V.val s.graph = S V s.a s.b :=
  (ordered.eq V ⟨0, s.ap⟩).symm

private lemma Slot.cell (s : Slot) (V : Global T) (i : Digit) :
    Has V (factor s.graph) (permits i) (s.cost V i) := by
  fin_cases i
  · refine point (x := (0 : Fin 2)) (.inr rfl) s.ap ?_
    exact Real.coe_toNNReal _ s.ap.le
  · refine point (x := (1 : Fin 2)) (.inr rfl) s.bp ?_
    exact Real.coe_toNNReal _ s.bp.le
  · change Has V _ _ (S V s.a s.b)
    rw [← s.full]
    exact ⟨V.pos _, s.graph, le_rfl, ⟨id, fun _ => .inl rfl, fun _ _ _ h => h, fun _ => rfl⟩⟩

private structure Tag where
  l : Digit
  r : Digit
  i : Digit
  j : Digit
  k : Digit

private def reads (u v w : Tag) :=
  Ak 2 u.l v.l w.l ∧ Ak 2 u.r v.r w.r ∧ ok u.i v.i w.i ∧ ok u.j v.j w.j ∧ ok u.k v.k w.k

private instance (u v w : Tag) : Decidable (reads u v w) := by
  unfold reads Ak ok
  infer_instance

private def aux (s t u : Slot) :=
  Signed.product s.graph (Signed.product t.graph u.graph)

private def cut (D : Board) (J L : Mask) (s t u : Slot) :
    Pattern (prod (prod (arena D J) (arena D L)) (factor (aux s t u))) Tag where
  part p w := (part D J p.l w.1.1 ∧ part D L p.r w.1.2) ∧
    permits p.i w.2.1 ∧ permits p.j w.2.2.1 ∧ permits p.k w.2.2.2
  reads i j k := decide (reads i j k)
  test := by
    rintro i j k x y z ⟨⟨a, b⟩, c, d, e⟩ ⟨⟨f, g⟩, h, o, p⟩ ⟨⟨m, n⟩, q, r, w⟩ ⟨⟨l, j⟩, i₁, i₂, i₃⟩
    exact decide_eq_true ⟨signs a f m l, signs b g n j, ok_of c h q i₁,
      ok_of d o r i₂, ok_of e p w i₃⟩

private lemma vertex (s t u : Slot) (p : Tag) {a b : ℝ} (X : Price V D J p.l a)
    (Y : Price V D L p.r b) :
    (cut D J L s t u).Priced V [p] (a * b * (s.cost V p.i * (t.cost V p.j * u.cost V p.k))) := by
  have e := (s.cell V p.i).product ((t.cell V p.j).product (u.cell V p.k))
  apply (cut D J L s t u).leaf p
  refine (X.product Y).product (e.embed (E := factor (aux s t u))
    (q := fun w => permits p.i w.1 ∧ permits p.j w.2.1 ∧ permits p.k w.2.2)
    (fun x => x) (fun _ h => h) (fun _ _ _ _ _ _ h => h) ?_)
  intro i _
  change ((s.graph.val.mass i.1 * (t.graph.val.mass i.2.1 * u.graph.val.mass i.2.2) : ℝ≥0) : ℝ) = _
  simp only [NNReal.coe_mul]
  rfl

private def loose (t : Axial.Contact V) : Slot := ⟨t.v, 1, t.vp, one_pos⟩
private def unit (t : Axial.Contact V) : Slot := ⟨t.x, t.y, t.xp, t.yp⟩

private lemma bill (t w v : Axial.Contact V) :
    V.val (aux (loose t) (loose w) (unit v)) = 1 / t.y * (1 / w.y) := by
  unfold aux
  rw [V.multiply _ _ _ rfl, V.multiply (loose w).graph (unit v).graph
    (Signed.product (loose w).graph (unit v).graph) rfl,
    Slot.full, Slot.full, Slot.full]
  change S V t.v 1 * (S V w.v 1 * S V v.x v.y) = _
  rw [Axial.Contact.value, Axial.Contact.value, v.unit, mul_one]

def bundle (V : Global T) (t w a : ℝ) :=
  S V (S V (a * (t * w)) (a * t)) (a * w)

def quote (t w v : Axial.Contact V) (x a y b : ℝ) :=
  let h := a * (t.v * w.v) + b * (t.v * (w.v * v.x))
  let i := a * w.v + a * b + b * (t.v * v.x)
  let j := a * t.v + b * ((1 / w.y) * v.x)
  let k := a + bundle V t.v w.v (b * v.y)
  S V (bundle V t.v w.v (x * y)) (S V (S V (S V (S V h i) j) k) (b * v.y))

def value (t w v : Axial.Contact V) (x a y b : ℝ) :=
  t.y * w.y * quote t w v x a y b

theorem price (h : Disjoint J L) (t w v : Axial.Contact V) {x a y b : ℝ}
    (X : Price V D J 1 x) (A : Price V D J 2 a)
    (Y : Price V D L 1 y) (B : Price V D L 2 b) :
    Price V D (J ∪ L) 2 (value t w v x a y b) := by
  let s := loose t
  let u := loose w
  let z := unit v
  have p := center V D J
  have q := center V D L
  have a₃ := vertex s u z ⟨2, 0, 0, 0, 2⟩ A q
  have b₇ := vertex s u z ⟨0, 2, 0, 0, 0⟩ p B
  have a₂ := vertex s u z ⟨2, 0, 1, 0, 2⟩ A q
  have d₀ := vertex s u z ⟨2, 2, 1, 1, 2⟩ A B
  have b₅ := vertex s u z ⟨0, 2, 0, 1, 0⟩ p B
  have a₁ := vertex s u z ⟨2, 0, 0, 1, 2⟩ A q
  have b₆ := vertex s u z ⟨0, 2, 1, 2, 0⟩ p B
  have a₀ := vertex s u z ⟨2, 0, 1, 1, 2⟩ A q
  have b₃ := vertex s u z ⟨0, 2, 0, 0, 1⟩ p B
  have b₁ := vertex s u z ⟨0, 2, 0, 1, 1⟩ p B
  have b₂ := vertex s u z ⟨0, 2, 1, 0, 1⟩ p B
  have b₀ := vertex s u z ⟨0, 2, 1, 1, 1⟩ p B
  have c₃ := vertex s u z ⟨1, 1, 0, 0, 2⟩ X Y
  have c₁ := vertex s u z ⟨1, 1, 0, 1, 2⟩ X Y
  have c₂ := vertex s u z ⟨1, 1, 1, 0, 2⟩ X Y
  have l₀ := a₃.join b₇ false rfl
  have l₁ := (a₂.join d₀ false rfl).join b₅ false rfl
  have l₂ := a₁.join b₆ false rfl
  have l₃ := a₀.join ((b₃.join b₁ true rfl).join b₂ true rfl) false rfl
  have low := (((l₀.join l₁ true rfl).join l₂ true rfl).join l₃ true rfl).join b₀ true rfl
  have high := (c₃.join c₁ true rfl).join c₂ true rfl
  have e := high.join low true rfl
  simp only [s, u, z, loose, unit, Slot.cost, show (1 : Digit) ≠ 0 by decide,
    show (2 : Digit) ≠ 0 by decide, show (2 : Digit) ≠ 1 by decide, ite_false, ite_true,
    v.unit, Axial.Contact.value, Bool.false_eq_true, one_mul, mul_one] at e
  apply stitch h
  have paid := Has.cancel (p := joinable D J L) (aux s u z) e
    (by
      rintro d ⟨i, hi, ⟨g, k⟩, _⟩
      refine ⟨i.l, i.r, g, k, ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with (((rfl|rfl)|rfl)|(((((rfl|rfl)|((rfl|rfl)|rfl))|(rfl|rfl))|
        (rfl|((rfl|rfl)|rfl)))|rfl)) <;> decide)
    (fun i => ⟨refl D J _, refl D L _⟩)
    (fun i _ => (mul_pos (weight_pos D J i.1) (weight_pos D L i.2)).le)
  unfold value quote bundle
  rw [bill, one_div, one_div, ← mul_inv, div_inv_eq_mul, mul_comm] at paid
  convert paid using 1
  ring_nf

private lemma stretch (a b : ℝ) {c : ℝ} (h : 0 < c) :
    S V (c * a) (c * b) = c * S V a b := by
  unfold S
  rw [← ordered.scale V _ h.le]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma normalized (t w v : Axial.Contact V) {x a y b : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hb : 0 < b) :
    value t w v x a y b =
    let z := b * v.x
    let q := b * v.y
    let r := S V (S V (t.v * w.v) t.v) w.v
    let h := t.v * w.v * (a + z)
    let i := w.v * a + a * b + t.v * z
    let j := t.v * a + z * w.y⁻¹
    t.y * w.y * S V (x * y * r) (S V (S V (S V (S V h i) j) (a + q * r)) q) := by
  unfold value quote bundle
  rw [stretch _ _ (mul_pos hx hy), stretch _ _ (mul_pos hx hy),
    stretch _ _ (mul_pos hb v.yp), stretch _ _ (mul_pos hb v.yp)]
  dsimp only
  ring_nf

/-- A two-position variant. The first position has unit price. The
last slot of the common pattern is unrestricted throughout. -/
def pair (t w : Axial.Contact V) (x a y b : ℝ) :=
  let q := a * t.y
  let z := a * t.x
  w.y * S V (w.v * (x * y)) (S V (S V (S V (a * b + w.v * z) (z + w.v * b)) (b + w.v * q)) q)

theorem pair_price (h : Disjoint J L) (t w : Axial.Contact V) {x a y b : ℝ}
    (X : Price V D J 1 x) (A : Price V D J 2 a)
    (Y : Price V D L 1 y) (B : Price V D L 2 b) :
    Price V D (J ∪ L) 2 (pair t w x a y b) := by
  let s := unit t
  let u := loose w
  have p := center V D J
  have q := center V D L
  have c := vertex s u s ⟨1, 1, 2, 0, 2⟩ X Y
  have d := vertex s u s ⟨2, 2, 2, 1, 2⟩ A B
  have a₃ := vertex s u s ⟨2, 0, 0, 0, 2⟩ A q
  have a₁ := vertex s u s ⟨2, 0, 0, 1, 2⟩ A q
  have a₂ := vertex s u s ⟨2, 0, 1, 0, 2⟩ A q
  have a₀ := vertex s u s ⟨2, 0, 1, 1, 2⟩ A q
  have b₁ := vertex s u s ⟨0, 2, 2, 0, 2⟩ p B
  have b₀ := vertex s u s ⟨0, 2, 2, 1, 2⟩ p B
  have l := d.join a₃ false rfl
  have m := a₁.join b₁ false rfl
  have n := b₀.join a₂ false rfl
  have e := c.join (((l.join m true rfl).join n true rfl).join a₀ true rfl) true rfl
  simp only [s, u, loose, unit, Slot.cost, show (1 : Digit) ≠ 0 by decide,
    show (2 : Digit) ≠ 0 by decide, show (2 : Digit) ≠ 1 by decide, ite_false, ite_true,
    t.unit, Bool.false_eq_true, one_mul, mul_one] at e
  apply stitch h
  have paid := Has.cancel (p := joinable D J L) (aux s u s) e
    (by
      rintro z ⟨i, hi, ⟨g, k⟩, _⟩
      refine ⟨i.l, i.r, g, k, ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with (rfl|((((rfl|rfl)|(rfl|rfl))|(rfl|rfl))|rfl)) <;> decide)
    (fun i => ⟨refl D J _, refl D L _⟩)
    (fun i _ => (mul_pos (weight_pos D J i.1) (weight_pos D L i.2)).le)
  have bill₂ : V.val (aux s u s) = 1 / w.y := by
    unfold aux
    rw [V.multiply _ _ _ rfl, V.multiply u.graph s.graph (Signed.product u.graph s.graph) rfl,
      Slot.full, Slot.full]
    change S V t.x t.y * (S V w.v 1 * S V t.x t.y) = _
    rw [t.unit, w.value, mul_one, one_mul]
  rw [bill₂, one_div, div_inv_eq_mul, mul_comm] at paid
  unfold pair
  convert paid using 1
  ring_nf

end Shannon.Parity.Triple
