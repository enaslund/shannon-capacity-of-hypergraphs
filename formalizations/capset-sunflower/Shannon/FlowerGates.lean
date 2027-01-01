module

public import Shannon.FlowerTable
public import Shannon.FlowerGeomBlocks

@[expose] public section

/-!
# Contacts and supporting forms for sunflower comparisons

Log variables 0 through 6 represent the two six-site arms, the signed
unit price, the sunflower capacity, the five-site even block and the
two four-site blocks. Contact variables begin at 8.
-/

namespace Shannon.Flower.Wide
open Tensor Target
open Shannon.Flower.Stream

structure Panel (b : Book) where
  V : Global (Binary.sun 1)
  high : S V 1 1 ≤ 2
  level : ℕ
  saved : ℕ → ℝ
  x : ℕ → (g : Kind) → g.Index → ℝ
  law : ∀ i g, Contact (g.model.price V) (b.freq i g) (x i g)

namespace Panel

noncomputable def make (b : Book) (V : Global (Binary.sun 1)) (h : S V 1 1 ≤ 2) :
    Panel b := by
  have e (i : ℕ) (k : Kind) := (k.model.contactLaws V).exists_contact
    (p := b.freq i k) (fun j => (b.freq_pos i k j).le) (b.sum_freq i k)
  exact ⟨V, h, 0, fun _ => 0, fun i k => (e i k).choose, fun i k => (e i k).choose_spec⟩

noncomputable section
variable {b : Book} (M : Panel b)

lemma xp (i : ℕ) (g : Kind) (j : g.Index) : 0 < M.x i g j :=
  (b.freq_pos i g j).trans_le ((M.law i g).le j)

lemma xu (i : ℕ) (g : Kind) (j : g.Index) : M.x i g j ≤ 1 :=
  (g.model.lower M.V (M.x i g) j).trans_eq (M.law i g).unit

lemma lowerU : 1 ≤ A M.V 1 1 1 := signed.lower M.V ![1, 1, 1] 0
lemma lowerS : 1 ≤ S M.V 1 1 := ordered.lower M.V ![1, 1] 1

def entry (g : Kind) (j : ℕ) : g.Index := Fin.ofNat g.size j

def coord : ℕ → ℝ
  | 0 => (Mask.P M.V)
  | 1 => (Mask.Q M.V)
  | 2 => A M.V 1 1 1
  | 3 => S M.V 1 1
  | 4 => (Mask.B M.V)
  | 5 => (Mask.W M.V)
  | 6 => (Mask.G M.V)
  | 7 => 1
  | i + 8 =>
    let j := i / 4
    let k := b.kind j
    M.x j k (entry k (i % 4))

def delta : Wallet := ⟨fun i => Real.log (M.coord i), M.level, M.saved⟩

def extend (r : ℝ) : Panel b :=
  { M with level := M.level + 1, saved := fun i => if i = M.level then r else M.saved i }

private lemma block_range (V : Global (Binary.sun 1)) (l : List ℕ)
    (h : l ≠ []) (e : l.length ≤ 128) :
    1 / 5000000000000000000 ≤ V.val (Mask.block l h) ∧ V.val (Mask.block l h) ≤ 128 := by
  obtain ⟨ha, hb⟩ := Mask.bounds V h
  exact ⟨(by norm_num : (1 : ℝ) / 5000000000000000000 ≤ 1).trans ha,
    hb.trans (by exact_mod_cast e)⟩

lemma range (i : ℕ) : 1 / 5000000000000000000 ≤ M.coord i ∧ M.coord i ≤ 128 := by
  match i with
  | 0 => exact block_range M.V Mask.odd (by decide) (by decide)
  | 1 => exact block_range M.V Mask.even (by decide) (by decide)
  | 2 => rw [coord]; constructor <;> linarith [M.lowerU, A_total M.V]
  | 3 => rw [coord]; constructor <;> linarith [M.lowerS, M.high]
  | 4 => exact block_range M.V Mask.five (by decide) (by decide)
  | 5 => exact block_range M.V Mask.four (by decide) (by decide)
  | 6 => exact block_range M.V Mask.side (by decide) (by decide)
  | 7 => rw [coord]; norm_num
  | i + 8 =>
    rw [coord]
    exact ⟨(b.freq_low _ _ _).trans ((M.law _ _).le _), (M.xu _ _ _).trans (by norm_num)⟩

abbrev L := Quote.Valid M.delta

lemma direct (i : ℕ) : M.L (b.point i) (M.coord i) :=
  (Quote.valid_key (b.estimate i) (x := M.delta) (i := i) (u := M.coord i)
    (by linarith [(M.range i).1]) rfl).1

lemma inverse (i : ℕ) : M.L (b.inv i) (M.coord i)⁻¹ :=
  (Quote.valid_key (b.estimate i) (x := M.delta) (i := i) (u := M.coord i)
    (by linarith [(M.range i).1]) rfl).2

lemma coord_slot (i : ℕ) (g : Kind) (h : b.kind i = g) (j : g.Index) :
    M.coord (b.slot i g j) = M.x i g j := by
  have tie : M.x i g (b.representative i g j) = M.x i g j := by
    unfold Book.representative
    split
    next he =>
      exact Kind.tied (M.law i g) (b.freq_pos i g) (b.sum_freq i g) (by
        simp only [Book.freq, he.1])
    · rfl
  have hk : g.size ≤ 4 := by cases g <;> decide
  rw [← tie]
  let l := b.representative i g j
  have hl : l.val < 4 := l.isLt.trans_le hk
  rw [Book.slot, coord]
  rw [show (4 * i + l.val) / 4 = i by omega, show (4 * i + l.val) % 4 = l.val by omega]
  subst g
  have e : entry (b.kind i) l.val = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
  rw [e]

lemma point (i : ℕ) (g : Kind) (j : g.Index) : M.L (b.atPoint i g j) (M.x i g j) := by
  unfold Book.atPoint
  split
  next h => simpa only [M.coord_slot i g h j] using M.direct (b.slot i g j)
  · exact (M.xp i g j).le

lemma coeff (i : ℕ) (g : Kind) (j : g.Index) :
    M.L (b.coeff i g j) (b.freq i g j / M.x i g j) := by
  unfold Book.coeff
  split
  next h =>
    rw [div_eq_mul_inv]
    refine (Quote.Valid.ratio (b.total_pos i g)).mul ?_
    simpa only [M.coord_slot i g h j] using M.inverse (b.slot i g j)
  · exact (div_pos (b.freq_pos i g j) (M.xp i g j)).le

end
end Panel
end Shannon.Flower.Wide

/-!
## Supporting forms at contacts

The selector of a form is twice the contact index plus its exchange
bit. At each addition we split the multiplicity in proportion to
the current estimates.
-/

namespace Shannon.Flower.Wide
open Tensor Target

def side (c : ℕ) : Bool := c % 2 == 1

namespace Book
variable (b : Book)

def form (g : Kind) (c : ℕ) (z : g.Index → Quote) : Quote :=
  collect (· + ·) g.last fun j => b.coeff (c / 2) g (g.order (side c) j) * z j

def compare (i : ℕ) (g : Kind) (c : ℕ) := b.form g c (b.atPoint i g)

def complete (i : ℕ) := b.form .tri (2 * i) ![.idle, 1, 1]

end Book

namespace Panel
variable {b : Book} (M : Panel b)

lemma form (g : Kind) (c : ℕ) {a : g.Index → Quote} {u : g.Index → ℝ}
    (h : ∀ j, M.L (a j) (u j)) : M.L (b.form g c a) (g.model.price M.V u) := by
  have e := Kind.contact_order (M.law (c / 2) g) (side c)
  have d := e.support u (fun i => (h i).nonneg)
  refine Quote.Valid.mono ?_ d
  refine collect_sum (L := M.L) (fun x y => x.add y) ?_
  intro j
  simpa only [Function.comp_apply, div_mul_eq_mul_div] using
    (M.coeff (c / 2) g (g.order (side c) j)).mul (h j)

lemma compare (i : ℕ) (g : Kind) (c : ℕ) :
    M.L (b.compare i g c) 1 := (M.form g c (M.point i g)).mono (M.law i g).unit.le

lemma coeff_le (i : ℕ) (g : Kind) (j : g.Index) : M.L (b.coeff i g j) 1 :=
  (M.coeff i g j).mono (div_le_one_of_le₀ ((M.law _ _).le j) (M.xp _ _ j).le)

lemma point_le (i : ℕ) (g : Kind) (j : g.Index) : M.L (b.atPoint i g j) 1 :=
  (M.point i g j).mono (M.xu _ _ j)

private lemma opposite {T : Graph} (V : Global T) : A V 0 1 1 ≤ 1 := by
  conv_rhs => rw [← Binary.atom_price V 1 zero_lt_one]
  refine signed.of_active V _ (fun _ => ()) ?_ ?_
  · have hn (i : {i // (0 : ℝ) < ![0, 1, 1] i}) : i.val ≠ 0 := by
      intro e
      have j := i.property
      rw [e] at j
      exact lt_irrefl _ j
    exact fun i j k _ => .inr (.inl ⟨hn i, hn j, hn k⟩)
  · rintro ⟨i, h⟩
    fin_cases i
    · exact (lt_irrefl _ h).elim
    · rfl
    · rfl

lemma complete (i : ℕ) : M.L (b.complete i) 1 := by
  refine Quote.Valid.mono (M.form .tri (2 * i) (u := ![0, 1, 1]) ?_) (opposite M.V)
  change ∀ j : Fin 3, M.L (![.idle, 1, 1] j) (![0, 1, 1] j)
  intro j
  fin_cases j
  · exact (le_refl (0 : ℝ))
  · exact Quote.Valid.one
  · exact Quote.Valid.one

end Panel
end Shannon.Flower.Wide

/-!
## Lower prices for the finite gates

Binary selectors can use either single letter or a supporting form.
For the signed and shell alphabets we always use a supporting form.
-/

namespace Shannon.Flower.Wide
open Tensor Target

noncomputable section

def House {T : Graph} (V : Global T) (a b c d : ℝ) :=
  Cube.shell.price V ![a, b, c, d]

end

namespace Book
variable (b : Book)

def sun (k : ℕ) (a d : Quote) : Quote :=
  if k = 0 then a else if k = 1 then d else b.form .bin (2 * (k - 2)) ![a, d]

def tri (k : ℕ) (a d e : Quote) : Quote :=
  b.form .tri k ![a, d, e]

def house (k : ℕ) (a d e f : Quote) : Quote :=
  b.form .shell k ![a, d, e, f]

end Book

namespace Panel
variable {b : Book} (M : Panel b)
  {a d e f : Quote} {x y z w : ℝ}

lemma zero : M.L .idle 0 := le_rfl (a := (0 : ℝ))
lemma one : M.L 1 1 := Quote.Valid.one
lemma two : M.L 2 2 := by simpa using! Quote.Valid.num (x := M.delta) 2
lemma three : M.L 3 3 := by simpa using! Quote.Valid.num (x := M.delta) 3
lemma four : M.L 4 4 := by simpa using! Quote.Valid.num (x := M.delta) 4
lemma five : M.L 5 5 := by simpa using! Quote.Valid.num (x := M.delta) 5
lemma six : M.L 6 6 := by simpa using! Quote.Valid.num (x := M.delta) 6
lemma ten : M.L 10 10 := by simpa using! Quote.Valid.num (x := M.delta) 10

lemma plus (ha : M.L a x) (hd : M.L d y) : M.L (a + d) (x + y) := ha.add hd
lemma mul (ha : M.L a x) (hd : M.L d y) : M.L (a * d) (x * y) := ha.mul hd

lemma sun (k : ℕ) (ha : M.L a x) (hd : M.L d y) :
    M.L (b.sun k a d) (S M.V x y) := by
  unfold Book.sun
  split
  · exact ha.mono (ordered.lower M.V ![x, y] 0)
  split
  · exact hd.mono (ordered.lower M.V ![x, y] 1)
  refine M.form .bin _ (u := ![x, y]) ?_
  intro i
  fin_cases i <;> assumption

lemma tri (k : ℕ) (ha : M.L a x) (hd : M.L d y) (he : M.L e z) :
    M.L (b.tri k a d e) (A M.V x y z) := by
  refine M.form .tri k (u := ![x, y, z]) ?_
  intro i
  fin_cases i <;> assumption

lemma house (k : ℕ) (ha : M.L a x) (hd : M.L d y) (he : M.L e z) (hf : M.L f w) :
    M.L (b.house k a d e f) (House M.V x y z w) := by
  refine M.form .shell k (u := ![x, y, z, w]) ?_
  intro i
  fin_cases i <;> assumption

end Panel
end Shannon.Flower.Wide

/-! # Comparisons of contacts and the primary scalar bounds -/

namespace Shannon.Flower.Wide
open Tensor Target

inductive Basic where
  | bound (g : Kind) (i j : ℕ) (upper : Bool)
  | compare (g : Kind) (i c : ℕ)
  | complete (i : ℕ)
  | unit (k : ℕ)
  | signed (k : ℕ)
  | odd (k : ℕ)
  | even (k : ℕ)
  | five (k : ℕ)

def Basic.price (b : Book) : Basic → Quote
  | .bound g i j upper =>
    let l := Fin.ofNat g.size j
    if upper then b.atPoint i g l else b.coeff i g l
  | .compare g i c => b.compare i g c
  | .complete i => b.complete i
  | .unit k => b.sun k 1 1 * b.inv 3
  | .signed k => b.tri k 1 1 1 * b.inv 2
  | .odd k => b.house k 6 1 10 10 * b.inv 0
  | .even k => b.sun k (5 * b.point 2) (b.point 4) * b.inv 1
  | .five k => b.sun k (b.point 6) (b.point 5) * b.inv 4

namespace Panel
variable {b : Book} (M : Panel b)

lemma sigma : M.L (b.point 3) (S M.V 1 1) := M.direct 3
lemma u : M.L (b.point 2) (A M.V 1 1 1) := M.direct 2
lemma p : M.L (b.point 0) (Mask.P M.V) := M.direct 0
lemma q : M.L (b.point 1) (Mask.Q M.V) := M.direct 1
lemma fiveBlock : M.L (b.point 4) (Mask.B M.V) := M.direct 4
lemma pairs : M.L (b.point 5) (Mask.W M.V) := M.direct 5
lemma oddBlock : M.L (b.point 6) (Mask.G M.V) := M.direct 6

lemma pay_block (i : ℕ) {q : Quote} {r : ℝ} (hq : M.L q r) (h : r ≤ M.coord i) :
    M.L (q * b.inv i) 1 := by
  have hp : 0 < M.coord i := lt_of_lt_of_le (by norm_num) (M.range i).1
  exact (hq.mul (M.inverse i)).mono ((mul_inv_le_iff₀ hp).mpr (by rwa [one_mul]))

theorem basic (a : Basic) : M.L (Basic.price b a) 1 := by
  cases a with
  | bound g i j upper =>
    cases upper
    · exact M.coeff_le i g _
    · exact M.point_le i g _
  | compare g i c => exact M.compare i g c
  | complete i => exact M.complete i
  | unit k => exact M.pay_block 3 (M.sun k M.one M.one) le_rfl
  | signed k => exact M.pay_block 2 (M.tri k M.one M.one M.one) le_rfl
  | odd k => exact M.pay_block 0 (M.house k M.six M.one M.ten M.ten) (Mask.p_odd M.V)
  | even k => exact M.pay_block 1 (M.sun k (M.mul M.five M.u) M.fiveBlock) (Mask.p_even M.V)
  | five k => exact M.pay_block 4 (M.sun k M.oddBlock M.pairs) (Mask.p_five M.V)

end Panel
end Shannon.Flower.Wide
