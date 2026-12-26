module

public import Shannon.Products

@[expose] public section

/-!
# The 708 ternary words

Two seven-bit masks store the positions of the ones and twos. Each leaf
is labelled by the path in the paper. The center is 0. At the remaining
leaves the two leading digits specify an A₂ class and then an S₂ class.
The suffix is 0 for the isolated vertices, or 10, 11, 12 for the three
independent sets of the capset quotient.
-/

namespace Shannon.Ternary

abbrev Word := ℕ × ℕ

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
  have h : 128 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) hi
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
      have he := digit_table _ _ _ _ _ _ (bits hx i) (bits hy i) (bits hz i) (h ⟨i,hi⟩)
      simpa [third, zeros, hm] using he
    · obtain ⟨a,b⟩ := high hx (le_of_not_gt hi)
      obtain ⟨c,d⟩ := high hy (le_of_not_gt hi)
      obtain ⟨e,f⟩ := high hz (le_of_not_gt hi)
      simp [third, zeros, a,b,c,d,e,f]
  exact Prod.ext (Nat.eq_of_testBit_eq fun i => (hh i).1) (Nat.eq_of_testBit_eq fun i => (hh i).2)

/-- Three paths. Digits are stored as decimal numbers to match the paper. -/
def path (i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if i < 1000 then (i/100, (i/10)%10, 0, 0) else
    (i/1000, (i/100)%10, 1, i%10)

def crossing (i j k : ℕ) : Bool :=
  let (a,b,c,d) := path i
  let (e,f,g,h) := path j
  let (r,s,t,u) := path k
  if a != e || e != r then
    (a != 0 && e != 0 && r != 0) || (a == 0 && e == r) ||
      (e == 0 && a == r) || (r == 0 && e == a)
  else if b != f || f != s then b+f+s == 1
  else if c != g || g != t then false
  else d != h && h != u && d != u

def mask (l : List Word) : ℕ :=
  l.foldr (fun x m => m ||| (1 <<< index x)) 0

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

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000
def leaves : List (ℕ × List Word) := [
  (0, [
    (2, 0), (0, 2), (6, 0), (4, 2), (8, 4), (0, 12), (16, 4),
    (0, 20), (32, 4), (0, 36), (64, 4), (0, 68)]),
  (100, [
    (58, 0), (56, 2), (60, 0), (56, 4), (50, 8), (48, 10), (52, 8),
    (48, 12), (42, 16), (40, 18), (44, 16), (40, 20), (34, 24), (32, 26),
    (36, 24), (32, 28), (26, 32), (24, 34), (28, 32), (24, 36), (18, 40),
    (16, 42), (20, 40), (16, 44), (10, 48), (8, 50), (12, 48), (8, 52),
    (2, 56), (0, 58), (4, 56), (0, 60), (90, 0), (88, 2), (92, 0),
    (88, 4), (82, 8), (80, 10), (84, 8), (80, 12), (74, 16), (72, 18),
    (76, 16), (72, 20), (66, 24), (64, 26), (68, 24), (64, 28), (26, 64),
    (24, 66), (28, 64), (24, 68), (18, 72), (16, 74), (20, 72), (16, 76),
    (10, 80), (8, 82), (12, 80), (8, 84), (2, 88), (0, 90), (4, 88),
    (0, 92)]),
  (1010, [
    (47, 0), (46, 1), (43, 4), (42, 5), (39, 8), (38, 9), (35, 12),
    (34, 13), (57, 0), (56, 1), (41, 16), (40, 17), (15, 32), (14, 33),
    (11, 36), (10, 37), (7, 40), (6, 41), (3, 44), (2, 45), (25, 32),
    (24, 33), (9, 48), (8, 49), (87, 0), (86, 1), (83, 4), (82, 5),
    (89, 0), (88, 1), (71, 16), (70, 17), (67, 20), (66, 21), (73, 16),
    (72, 17), (103, 0), (102, 1), (99, 4), (98, 5), (71, 32), (70, 33),
    (67, 36), (66, 37), (23, 64), (22, 65), (19, 68), (18, 69), (25, 64),
    (24, 65), (7, 80), (6, 81), (3, 84), (2, 85), (9, 80), (8, 81),
    (39, 64), (38, 65), (35, 68), (34, 69), (7, 96), (6, 97), (3, 100),
    (2, 101)]),
  (1011, [
    (45, 2), (44, 3), (41, 6), (40, 7), (37, 10), (36, 11), (33, 14),
    (32, 15), (49, 8), (48, 9), (33, 24), (32, 25), (13, 34), (12, 35),
    (9, 38), (8, 39), (5, 42), (4, 43), (1, 46), (0, 47), (17, 40),
    (16, 41), (1, 56), (0, 57), (85, 2), (84, 3), (81, 6), (80, 7),
    (81, 8), (80, 9), (69, 18), (68, 19), (65, 22), (64, 23), (65, 24),
    (64, 25), (101, 2), (100, 3), (97, 6), (96, 7), (69, 34), (68, 35),
    (65, 38), (64, 39), (21, 66), (20, 67), (17, 70), (16, 71), (17, 72),
    (16, 73), (5, 82), (4, 83), (1, 86), (0, 87), (1, 88), (0, 89),
    (37, 66), (36, 67), (33, 70), (32, 71), (5, 98), (4, 99), (1, 102),
    (0, 103)]),
  (1012, [
    (33, 0), (32, 1), (1, 32), (0, 33), (65, 0), (64, 1), (1, 64),
    (0, 65)]),
  (110, [
    (19, 0), (18, 1), (17, 2), (16, 3), (21, 0), (20, 1), (17, 4),
    (16, 5), (3, 16), (2, 17), (1, 18), (0, 19), (5, 16), (4, 17),
    (1, 20), (0, 21), (125, 0), (124, 1), (121, 4), (120, 5), (115, 8),
    (114, 9), (113, 10), (112, 11), (107, 16), (106, 17), (105, 18), (104, 19),
    (101, 24), (100, 25), (97, 28), (96, 29), (91, 32), (90, 33), (89, 34),
    (88, 35), (85, 40), (84, 41), (81, 44), (80, 45), (77, 48), (76, 49),
    (73, 52), (72, 53), (67, 56), (66, 57), (65, 58), (64, 59), (59, 64),
    (58, 65), (57, 66), (56, 67), (53, 72), (52, 73), (49, 76), (48, 77),
    (45, 80), (44, 81), (41, 84), (40, 85), (35, 88), (34, 89), (33, 90),
    (32, 91), (29, 96), (28, 97), (25, 100), (24, 101), (19, 104), (18, 105),
    (17, 106), (16, 107), (11, 112), (10, 113), (9, 114), (8, 115), (5, 120),
    (4, 121), (1, 124), (0, 125)]),
  (1110, [
    (11, 0), (9, 2), (13, 0), (9, 4), (3, 8), (1, 10), (5, 8),
    (1, 12), (54, 0), (50, 4), (56, 0), (48, 8), (38, 16), (34, 20),
    (22, 32), (18, 36), (24, 32), (16, 40), (6, 48), (2, 52), (78, 0),
    (74, 4), (70, 8), (66, 12), (88, 0), (80, 8), (102, 0), (98, 4),
    (70, 32), (66, 36), (14, 64), (10, 68), (6, 72), (2, 76), (24, 64),
    (16, 72), (38, 64), (34, 68), (6, 96), (2, 100)]),
  (1111, [
    (10, 1), (8, 3), (12, 1), (8, 5), (2, 9), (0, 11), (4, 9),
    (0, 13), (52, 2), (48, 6), (36, 18), (32, 22), (40, 16), (32, 24),
    (20, 34), (16, 38), (4, 50), (0, 54), (8, 48), (0, 56), (76, 2),
    (72, 6), (68, 10), (64, 14), (72, 16), (64, 24), (100, 2), (96, 6),
    (68, 34), (64, 38), (12, 66), (8, 70), (4, 74), (0, 78), (8, 80),
    (0, 88), (36, 66), (32, 70), (4, 98), (0, 102)]),
  (1112, [
    (8, 0), (0, 8), (32, 0), (0, 32), (64, 0), (0, 64)]),
  (200, [
    (104, 0), (110, 0), (108, 2), (104, 4), (96, 8), (102, 8), (100, 10),
    (96, 12), (112, 0), (118, 0), (116, 2), (112, 4), (96, 16), (102, 16),
    (100, 18), (96, 20), (72, 32), (78, 32), (76, 34), (72, 36), (64, 40),
    (70, 40), (68, 42), (64, 44), (80, 32), (86, 32), (84, 34), (80, 36),
    (64, 48), (70, 48), (68, 50), (64, 52), (40, 64), (46, 64), (44, 66),
    (40, 68), (32, 72), (38, 72), (36, 74), (32, 76), (48, 64), (54, 64),
    (52, 66), (48, 68), (32, 80), (38, 80), (36, 82), (32, 84), (8, 96),
    (14, 96), (12, 98), (8, 100), (0, 104), (6, 104), (4, 106), (0, 108),
    (16, 96), (22, 96), (20, 98), (16, 100), (0, 112), (6, 112), (4, 114),
    (0, 116)]),
  (2010, [
    (27, 0), (26, 1), (27, 4), (26, 5), (19, 8), (18, 9), (19, 12),
    (18, 13), (11, 16), (10, 17), (11, 20), (10, 21), (3, 24), (2, 25),
    (3, 28), (2, 29), (51, 0), (50, 1), (51, 4), (50, 5), (35, 16),
    (34, 17), (35, 20), (34, 21), (19, 32), (18, 33), (19, 36), (18, 37),
    (3, 48), (2, 49), (3, 52), (2, 53), (75, 0), (74, 1), (75, 4),
    (74, 5), (67, 8), (66, 9), (67, 12), (66, 13), (109, 0), (108, 1),
    (101, 8), (100, 9), (117, 0), (116, 1), (101, 16), (100, 17), (11, 64),
    (10, 65), (11, 68), (10, 69), (3, 72), (2, 73), (3, 76), (2, 77),
    (45, 64), (44, 65), (37, 72), (36, 73), (53, 64), (52, 65), (37, 80),
    (36, 81)]),
  (2011, [
    (25, 2), (24, 3), (25, 6), (24, 7), (17, 10), (16, 11), (17, 14),
    (16, 15), (9, 18), (8, 19), (9, 22), (8, 23), (1, 26), (0, 27),
    (1, 30), (0, 31), (49, 2), (48, 3), (49, 6), (48, 7), (33, 18),
    (32, 19), (33, 22), (32, 23), (17, 34), (16, 35), (17, 38), (16, 39),
    (1, 50), (0, 51), (1, 54), (0, 55), (73, 2), (72, 3), (73, 6),
    (72, 7), (65, 10), (64, 11), (65, 14), (64, 15), (77, 32), (76, 33),
    (69, 40), (68, 41), (85, 32), (84, 33), (69, 48), (68, 49), (9, 66),
    (8, 67), (9, 70), (8, 71), (1, 74), (0, 75), (1, 78), (0, 79),
    (13, 96), (12, 97), (5, 104), (4, 105), (21, 96), (20, 97), (5, 112),
    (4, 113)]),
  (2012, [
    (13, 0), (12, 1), (5, 8), (4, 9), (21, 0), (20, 1), (5, 16),
    (4, 17)]),
  (210, [
    (33, 0), (32, 1), (39, 0), (38, 1), (37, 2), (36, 3), (33, 4),
    (32, 5), (42, 0), (40, 2), (42, 4), (40, 6), (34, 8), (32, 10),
    (34, 12), (32, 14), (1, 32), (0, 33), (7, 32), (6, 33), (5, 34),
    (4, 35), (1, 36), (0, 37), (10, 32), (8, 34), (10, 36), (8, 38),
    (2, 40), (0, 42), (2, 44), (0, 46), (65, 0), (64, 1), (71, 0),
    (70, 1), (69, 2), (68, 3), (65, 4), (64, 5), (108, 0), (100, 8),
    (121, 0), (120, 1), (121, 4), (120, 5), (119, 8), (118, 9), (117, 10),
    (116, 11), (111, 16), (110, 17), (109, 18), (108, 19), (97, 24), (96, 25),
    (97, 28), (96, 29), (76, 32), (68, 40), (95, 32), (94, 33), (93, 34),
    (92, 35), (81, 40), (80, 41), (81, 44), (80, 45), (73, 48), (72, 49),
    (73, 52), (72, 53), (71, 56), (70, 57), (69, 58), (68, 59), (1, 64),
    (0, 65), (7, 64), (6, 65), (5, 66), (4, 67), (1, 68), (0, 69),
    (44, 64), (36, 72), (63, 64), (62, 65), (61, 66), (60, 67), (49, 72),
    (48, 73), (49, 76), (48, 77), (41, 80), (40, 81), (41, 84), (40, 85),
    (39, 88), (38, 89), (37, 90), (36, 91), (12, 96), (4, 104), (25, 96),
    (24, 97), (25, 100), (24, 101), (23, 104), (22, 105), (21, 106), (20, 107),
    (15, 112), (14, 113), (13, 114), (12, 115), (1, 120), (0, 121), (1, 124),
    (0, 125)]),
  (2110, [
    (26, 0), (26, 4), (18, 8), (18, 12), (10, 16), (10, 20), (2, 24),
    (2, 28), (82, 0), (82, 4), (66, 16), (66, 20), (116, 0), (100, 16),
    (18, 64), (18, 68), (2, 80), (2, 84), (52, 64), (36, 80)]),
  (2111, [
    (24, 2), (24, 6), (16, 10), (16, 14), (8, 18), (8, 22), (0, 26),
    (0, 30), (80, 2), (80, 6), (64, 18), (64, 22), (84, 32), (68, 48),
    (16, 66), (16, 70), (0, 82), (0, 86), (20, 96), (4, 112)]),
  (2112, [
    (20, 0), (4, 16)])]

theorem sizes : leaves.map (fun l => (l.1, l.2.length)) =
    [(0, 12), (100, 64), (1010, 64), (1011, 64), (1012, 8), (110, 80), (1110, 40), (1111, 40), (1112, 6), (200, 64), (2010, 64), (2011, 64), (2012, 8), (210, 120), (2110, 20), (2111, 20), (2112, 2)] := by
  decide +kernel
/-- A path is forbidden for the third word if the first separation
would violate a quotient. A repeated path is handled by the diagonal. -/
def forbidden (i j : ℕ) (rows : List (ℕ × List Word)) : ℕ :=
  rows.foldr (fun r s => if crossing i j r.1 then s else s ||| mask r.2) 0

private theorem forbidden_mem (rows : List (ℕ × List Word)) (i j k : ℕ) (zs : List Word)
    (hz : (k,zs) ∈ rows) (z : Word) (h : z ∈ zs) (h' : crossing i j k = false) :
    Nat.testBit (forbidden i j rows) (index z) = true := by
  induction rows with
  | nil => simp at hz
  | cons a l ih =>
    rw [List.mem_cons] at hz
    change Nat.testBit (if crossing i j a.1 then forbidden i j l else
      forbidden i j l ||| mask a.2) (index z) = true
    rcases hz with rfl | hx
    · simp [h', mask_mem h]
    · split <;> simp [ih hx]

/-- Distinct words at one leaf must be independent. A triple of equal
words at different paths still has to pass the label test. -/
def compareRows (u v : ℕ × List Word) : Bool :=
  let ban := forbidden u.1 v.1 leaves
  let other := forbidden u.1 v.1 (leaves.filter (fun r => r.1 != u.1))
  u.2.all fun x => v.2.all fun y =>
    if u.1 == v.1 && x == y then !(other.testBit (index x))
    else !(ban.testBit (index (third x y)))

theorem wellformed : leaves.all (fun r => r.2.all valid) = true := by decide +kernel

theorem distinct : ∀ r ∈ leaves, r.2.Nodup := by decide +kernel

private theorem checkNext {r : ℕ × List Word} {rs : List (ℕ × List Word)}
    (h : leaves.all (compareRows r) = true)
    (hs : rs.all (fun u => leaves.all (compareRows u)) = true) :
    (r :: rs).all (fun u => leaves.all (compareRows u)) = true := by
  rw [List.all_cons, h, hs, Bool.and_self]

-- Split the kernel computation by the first path to limit peak memory.
set_option maxHeartbeats 270000000 in
theorem all_pairs : leaves.all (fun u => leaves.all (compareRows u)) = true := by
  iterate 17
    apply checkNext
    · decide +kernel
  rfl

theorem check (i j k : ℕ) (xs ys zs : List Word)
    (hi : (i,xs) ∈ leaves) (hj : (j,ys) ∈ leaves) (hk : (k,zs) ∈ leaves)
    (x y z : Word) (hx : x ∈ xs) (hy : y ∈ ys) (hz : z ∈ zs)
    (h : ∀ l, C3 (digit x l) (digit y l) (digit z l)) :
    crossing i j k = true ∨ (i=j ∧ j=k ∧ x=y ∧ y=z) := by
  have av (r : ℕ) (xs : List Word) (hr : (r,xs) ∈ leaves) (x : Word) (h : x ∈ xs) :
      valid x = true :=
    List.all_eq_true.mp (List.all_eq_true.mp wellformed (r,xs) hr) x h
  have hx' := av _ _ hi _ hx
  have he := complete hx' (av _ _ hj _ hy) (av _ _ hk _ hz) h
  have hc : compareRows (i,xs) (j,ys) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp all_pairs (i,xs) hi) (j,ys) hj
  unfold compareRows at hc
  have hd := List.all_eq_true.mp (List.all_eq_true.mp hc x hx) y hy
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  by_cases hyes : crossing i j k = true
  · exact Or.inl hyes
  have hno : crossing i j k = false := by simpa using hyes
  right
  split at hd
  · rename_i cond
    obtain ⟨rfl,rfl⟩ := cond
    have he' : third x x = x := complete hx' hx' hx' (fun _ => C3_diag _)
    rw [he'] at he
    subst z
    by_cases hi' : k = i
    · exact ⟨rfl,hi'.symm,rfl,rfl⟩
    · have hk' : (k,zs) ∈ leaves.filter (fun r => r.1 != i) :=
        List.mem_filter.mpr ⟨hk, by simpa using hi'⟩
      have hb := forbidden_mem _ i i k zs hk' _ hz hno
      simp [hb] at hd
  · have hb := forbidden_mem leaves i j k zs hk _ hz hno
    simp [he,hb] at hd

end Shannon.Ternary
