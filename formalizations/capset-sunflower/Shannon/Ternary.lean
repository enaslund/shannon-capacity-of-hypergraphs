module

public import Shannon.Products

@[expose] public section

/-!
# Checking a ternary quotient by completing pairs

Represent a word by two disjoint seven-bit masks for its ones and
its twos. Two words determine the third word of a zero-sum triple.
The formula in `third` computes all seven letters at once.
-/

namespace Shannon.Ternary

abbrev Word := ℕ × ℕ

/-- For each mask in `free`, fill the indicated positions with either 1 or 2.
The masks `ones` and `twos` prescribe any additional nonzero letters. -/
def faces (free : List ℕ) (ones : ℕ := 0) (twos : ℕ := 0) : List Word :=
  free.flatMap fun f => (List.range 64).filterMap fun t =>
    if t &&& f = t then some (ones + (f - t), twos + t) else none

/-- Restrict the parity of the number of twos in four consecutive positions. -/
def parity (start p : ℕ) (ws : List Word) : List Word :=
  ws.filter fun w => ((List.range 4).countP fun j => w.2.testBit (start + j)) % 2 == p

def valid (x : Word) : Bool :=
  x.1 < 128 && x.2 < 128 && (x.1 &&& x.2) == 0

def index (x : Word) : ℕ := 128 * x.1 + x.2

def digit (x : Word) (i : Fin 7) : Fin 3 :=
  if x.1.testBit i then 1 else if x.2.testBit i then 2 else 0

def zeros (x : Word) : ℕ := 127 ^^^ (x.1 ||| x.2)

def third (x y : Word) : Word :=
  ((x.1 &&& y.1) ||| (x.2 &&& zeros y) ||| (zeros x &&& y.2),
   (x.2 &&& y.2) ||| (x.1 &&& zeros y) ||| (zeros x &&& y.1))

private lemma bits {x : Word} (hx : valid x) (i : ℕ) :
    (x.1.testBit i && x.2.testBit i) = false := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at hx
  simpa using congrArg (fun a : ℕ => a.testBit i) hx.2

private lemma high {x : Word} (hx : valid x) {i : ℕ} (hi : 7 ≤ i) :
    x.1.testBit i = false ∧ x.2.testBit i = false := by
  simp [valid] at hx
  have h : 128 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  exact ⟨Nat.testBit_lt_two_pow (hx.1.1.trans_le h), Nat.testBit_lt_two_pow (hx.1.2.trans_le h)⟩

private lemma digit_table (a b c d e f : Bool) (hx : (a && b) = false)
    (hy : (c && d) = false) (hz : (e && f) = false)
    (h : C3 (if a then 1 else if b then 2 else 0)
      (if c then 1 else if d then 2 else 0) (if e then 1 else if f then 2 else 0)) :
    ((a && c) || (b && !(c || d)) || (!(a || b) && d)) = e ∧
    ((b && d) || (a && !(c || d)) || (!(a || b) && c)) = f := by
  revert a b c d e f
  unfold C3
  decide +kernel

theorem complete {x y z : Word} (hx : valid x) (hy : valid y) (hz : valid z)
    (h : ∀ i, C3 (digit x i) (digit y i) (digit z i)) : third x y = z := by
  have hh (i : ℕ) :
      (third x y).1.testBit i = z.1.testBit i ∧ (third x y).2.testBit i = z.2.testBit i := by
    by_cases hi : i < 7
    · have hm : Nat.testBit 127 i = true := by
        simpa [hi] using (Nat.testBit_two_pow_sub_one (n := 7) i)
      have he := digit_table _ _ _ _ _ _ (bits hx i) (bits hy i) (bits hz i) (h ⟨i, hi⟩)
      simpa [third, zeros, hm] using he
    · obtain ⟨a, b⟩ := high hx (le_of_not_gt hi)
      obtain ⟨c, d⟩ := high hy (le_of_not_gt hi)
      obtain ⟨e, f⟩ := high hz (le_of_not_gt hi)
      simp [third, zeros, a, b, c, d, e, f]
  exact Prod.ext (Nat.eq_of_testBit_eq fun i => (hh i).1) (Nat.eq_of_testBit_eq fun i => (hh i).2)

def mask (l : List Word) : ℕ :=
  l.foldr (fun x m => m ||| (1 <<< index x)) 0

end Shannon.Ternary

/-!
## Checking a quotient by completing pairs

For each pair of labels, collect the words in all forbidden third
blocks in one bit mask. Each pair of words then requires a single
membership test for its zero-sum completion. The check also handles
coincident words in different blocks.
-/

namespace Shannon.WordCheck
open Ternary

private lemma mask_mem {z : Word} {l : List Word} (hz : z ∈ l) :
    (mask l).testBit (index z) = true := by
  induction l with
  | nil => simp at hz
  | cons a l ih =>
    rw [List.mem_cons] at hz
    change Nat.testBit (mask l ||| (1 <<< index a)) _ = true
    rcases hz with rfl | h
    · simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_self]
    · simp [ih h]

/-- A path is forbidden for the third word if the first separation
would violate a quotient. A repeated path is handled by the diagonal. -/
def forbidden (crossing : ℕ → ℕ → ℕ → Bool) (i j : ℕ) (rows : List (ℕ × List Word)) : ℕ :=
  rows.foldr (fun r s => if crossing i j r.1 then s else s ||| mask r.2) 0

private theorem forbidden_mem {crossing : ℕ → ℕ → ℕ → Bool} (rows : List (ℕ × List Word))
    (i j k : ℕ) (zs : List Word) (hz : (k, zs) ∈ rows) (z : Word)
      (h : z ∈ zs) (h' : crossing i j k = false) :
    Nat.testBit (forbidden crossing i j rows) (index z) = true := by
  induction rows with
  | nil => simp at hz
  | cons a l ih =>
    rw [List.mem_cons] at hz
    change Nat.testBit (if crossing i j a.1 then forbidden crossing i j l else
      forbidden crossing i j l ||| mask a.2) (index z) = true
    rcases hz with rfl | hx
    · simp [h', mask_mem h]
    · split <;> simp [ih hx]

/-- Test only sorted triples of labels. The test must pass in all
six orders, so the caller need not supply a symmetry proof. -/
def permitted (f : ℕ → ℕ → ℕ → Bool) (i j k : ℕ) : Bool :=
  decide (k < j) || (f i j k && f i k j && f j i k && f j k i && f k i j && f k j i)

/-- Distinct words at one leaf must be independent. A triple of equal
words at different paths still has to pass the label test. Skip any
pair with no forbidden completions. -/
def compareRows (leaves : List (ℕ × List Word)) (crossing : ℕ → ℕ → ℕ → Bool)
    (u v : ℕ × List Word) : Bool :=
  if v.1 < u.1 then true else
  let ban := forbidden (permitted crossing) u.1 v.1 leaves
  let other := forbidden (permitted crossing) u.1 v.1 (leaves.filter (fun r => r.1 != u.1))
  if ban == 0 then true else
  u.2.all fun x => v.2.all fun y =>
    if u.1 == v.1 && x == y then !(other.testBit (index x))
    else !(ban.testBit (index (third x y)))

theorem checkHead {α : Type} {p : α → Bool} {a : α} {l : List α}
    (ha : p a = true) (hl : l.all p = true) : (a :: l).all p = true := by
  simp [ha, hl]

private theorem check_le {leaves : List (ℕ × List Word)} {crossing : ℕ → ℕ → ℕ → Bool}
    (wellformed : leaves.all (fun r => r.2.all valid) = true)
    (all_pairs : leaves.all (fun u => leaves.all (compareRows leaves crossing u)) = true)
    {i j k : ℕ} {xs ys zs : List Word}
    (hi : (i, xs) ∈ leaves) (hj : (j, ys) ∈ leaves) (hk : (k, zs) ∈ leaves)
    {x y z : Word} (hx : x ∈ xs) (hy : y ∈ ys) (hz : z ∈ zs)
    (h : ∀ l, C3 (digit x l) (digit y l) (digit z l)) (hle : i ≤ j) :
    permitted crossing i j k = true ∨ (i = j ∧ j = k ∧ x = y ∧ y = z) := by
  have av (r : ℕ) (xs : List Word) (hr : (r, xs) ∈ leaves) (x : Word) (h : x ∈ xs) :
      valid x = true :=
    List.all_eq_true.mp (List.all_eq_true.mp wellformed (r, xs) hr) x h
  have hx' := av _ _ hi _ hx
  have he := complete hx' (av _ _ hj _ hy) (av _ _ hk _ hz) h
  have hc : compareRows leaves crossing (i, xs) (j, ys) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp all_pairs (i, xs) hi) (j, ys) hj
  by_cases hyes : permitted crossing i j k = true
  · exact Or.inl hyes
  have hno : permitted crossing i j k = false := by simpa using hyes
  have hne : forbidden (permitted crossing) i j leaves ≠ 0 := by
    intro e
    have ht := forbidden_mem leaves i j k zs hk _ hz hno
    simp [e] at ht
  simp only [compareRows, not_lt.mpr hle, ite_false, beq_iff_eq, hne] at hc
  have hd := List.all_eq_true.mp (List.all_eq_true.mp hc x hx) y hy
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  right
  split at hd
  · rename_i cond
    obtain ⟨rfl, rfl⟩ := cond
    have he' : third x x = x := complete hx' hx' hx' (fun _ => C3_diag _)
    rw [he'] at he
    subst z
    by_cases hi' : k = i
    · exact ⟨rfl, hi'.symm, rfl, rfl⟩
    · have hk' : (k, zs) ∈ leaves.filter (fun r => r.1 != i) :=
        List.mem_filter.mpr ⟨hk, by simpa using hi'⟩
      have hb := forbidden_mem _ i i k zs hk' _ hz hno
      simp [hb] at hd
  · have hb := forbidden_mem leaves i j k zs hk _ hz hno
    simp [he, hb] at hd

theorem check {leaves : List (ℕ × List Word)} {crossing : ℕ → ℕ → ℕ → Bool}
    (wellformed : leaves.all (fun r => r.2.all valid) = true)
    (all_pairs : leaves.all (fun u => leaves.all (compareRows leaves crossing u)) = true)
    (i j k : ℕ) (xs ys zs : List Word)
    (hi : (i, xs) ∈ leaves) (hj : (j, ys) ∈ leaves) (hk : (k, zs) ∈ leaves)
    (x y z : Word) (hx : x ∈ xs) (hy : y ∈ ys) (hz : z ∈ zs)
    (h : ∀ l, C3 (digit x l) (digit y l) (digit z l)) :
    crossing i j k = true ∨ (i = j ∧ j = k ∧ x = y ∧ y = z) := by
  have rot {u v w : Word} (p : ∀ l, C3 (digit u l) (digit v l) (digit w l)) :
      ∀ l, C3 (digit v l) (digit w l) (digit u l) :=
    fun l => by simpa only [C3, add_assoc, add_left_comm, add_comm] using p l
  have h' : ∀ l, C3 (digit y l) (digit x l) (digit z l) :=
    fun l => by simpa only [C3, add_comm (digit x l) (digit y l)] using h l
  have a := check_le wellformed all_pairs hi hj hk hx hy hz h
  have b := check_le wellformed all_pairs hj hk hi hy hz hx (rot h)
  have c := check_le wellformed all_pairs hk hi hj hz hx hy (rot (rot h))
  have d := check_le wellformed all_pairs hj hi hk hy hx hz h'
  have e := check_le wellformed all_pairs hi hk hj hx hz hy (rot h')
  have f := check_le wellformed all_pairs hk hj hi hz hy hx (rot (rot h'))
  grind only [permitted]

end Shannon.WordCheck
