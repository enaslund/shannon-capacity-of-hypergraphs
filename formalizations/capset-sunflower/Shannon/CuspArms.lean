module

public import Shannon.AxialIteration
import Mathlib.Tactic.Eval
meta import Shannon.Ternary

@[expose] public section

/-!
# Two asymmetric families of ternary words

In the first pair of binary coordinates we can use all twelve centers
on one branch, and ten on another. Eleven remain for every later pair.

The first six lists give the center sets. In each arm we record an
ordinary and a marked part. Within either part the low bit records
the projected trit and the next two bits distinguish the independent
points from the three colors of a ternary quotient.
-/

namespace Shannon.Axial.Cusp
open Ternary Words

def leaves : List (ℕ × List Word) := eval% [
  (0, [(3, 0), (1, 2), (0, 3)] ++ faces [4, 8, 16, 32]),
  (2, faces [3, 4, 8, 16, 32]),
  (4, faces [1] 0 2 ++ faces [4, 8, 16, 32]),
  (6, faces [2] 1 ++ faces [4, 8, 16, 32]),
  (8, [(0, 1)]),
  (10, [(2, 0)]),
  (16, faces [29, 30, 45, 46]),
  (19, faces [19] 4 ++ faces [20, 35, 36] 8 ++ parity 2 0 (faces [51])),
  (21, faces [19] 0 4 ++ faces [20, 35, 36] 0 8 ++ parity 2 1 (faces [51])),
  (23, faces [16, 32]),
  (25, faces [9, 10] ++ parity 2 1 (faces [61]) ++ parity 2 0 (faces [62])),
  (26, faces [19, 20, 36] 8 ++ parity 2 0 (faces [39, 51])),
  (27, faces [4] 1 ++ faces [4] 2),
  (28, faces [19, 20, 36] 0 8 ++ parity 2 1 (faces [39, 51])),
  (29, faces [4] 0 1 ++ faces [4] 0 2),
  (30, faces [4, 16, 32]),
  (32, faces [53, 54, 57, 58]),
  (35, parity 2 0 (faces [15]) ++ faces [11] 16 ++ faces [7, 20, 24] 32),
  (37, parity 2 1 (faces [15]) ++ faces [11] 0 16 ++ faces [7, 20, 24] 0 32),
  (39, faces [4, 8]),
  (40, faces [23, 52]),
  (41, faces [17, 18, 33, 34] ++ parity 2 1 (faces [61]) ++ parity 2 0 (faces [62])),
  (42, faces [11] 4 ++ faces [11, 24] 32),
  (44, faces [11] 0 4 ++ faces [11, 24] 0 32),
  (46, faces [8])]

def ordinary (i : ℕ) := [i, i + 3, i + 5, i + 7]
def west := ordinary 16 ++ [25, 26, 27, 28, 29, 30]
def east := ordinary 32 ++ [40, 41, 42, 44, 46]

/-- Inside an arm the first split is ordered. After it the only
possible proper readings have three different nonzero colors. -/
def inside (i j k : ℕ) : Bool :=
  if i / 16 != j / 16 || j / 16 != k / 16 then true
  else if i < 16 then !(i == j && j == k)
  else
    let t := (i / 8) % 2 + (j / 8) % 2 + (k / 8) % 2
    let a := i / 2 % 4
    let b := j / 2 % 4
    let c := k / 2 % 4
    t == 1 || (t != 2 && a != 0 && b != 0 && c != 0 && rainbow a b c)

theorem internal : leaves.all (fun u =>
    leaves.all (WordCheck.compareRows leaves (testBit inside) u)) = true := by
  decide +kernel

def source : ℕ → List ℕ
  | 8 | 12 | 17 | 19 => west
  | 16 | 20 | 9 | 11 => east
  | 10 => [4]
  | 18 => [6]
  | 13 | 21 => [2]
  | 14 => [8]
  | 22 => [10]
  | _ => [0]

/-- The two coordinates of a translation refer to the first two
remaining trits. A positive step in the second direction subtracts one. -/
def offset : ℕ → Word
  | 1 | 11 => (1, 0)
  | 2 | 13 | 17 => (0, 1)
  | 3 | 19 => (0, 2)
  | 4 | 9 | 21 => (2, 0)
  | 5 => (1, 2)
  | 8 => (3, 0)
  | 10 | 18 => (2, 1)
  | 16 => (0, 3)
  | _ => (0, 0)

def move (g : ℕ) (w : Word) := third (third w (offset g)) (0, 0)

def masks (g : ℕ) : Fin 2 × Fin 2 :=
  if g < 8 then (1, 1) else
  let b : Fin 2 × Fin 2 := match g % 8 with
    | 0 | 2 => (0, 0)
    | 1 | 6 => (1, 0)
    | 3 | 5 => (0, 1)
    | _ => (1, 1)
  if g < 16 then b else b.swap

def groups : List ℕ := [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22]

def copy (g b : ℕ) := (2 * g + b, leaves.flatMap fun r =>
  if r.1 ∈ source g ∧ r.1 % 2 = b then r.2.map (move g) else [])

def layer := groups.flatMap fun g => [copy g 0, copy g 1]

/-- Bits 0 to 6 label the paths 00, 010, 011, 100, 1010, 1011, 11.
Only an ordered split can separate a weak reading. -/
def branches (i j k : ℕ) : Bool :=
  let x := (1 <<< i) ||| (1 <<< j) ||| (1 <<< k)
  let count := fun d => (if i < d then 1 else 0) + (if j < d then 1 else 0) +
    (if k < d then 1 else 0)
  if i == j && j == k then true
  else if x &&& 7 != 0 then
    if x >= 8 then count 3 == 2 else count 1 == 2
  else x < 64 && count 4 == 2

def outside (i j k : ℕ) : Bool :=
  let lo := min i (min j k)
  let hi := max i (max j k)
  let mid := i + j + k - lo - hi
  if lo / 8 == hi / 8 && lo >= 8 then branches (i % 8) (j % 8) (k % 8)
  else if lo != 0 then true
  else if mid >= 8 then mid / 8 == hi / 8
  else if hi < 8 then !(mid == 0 && hi == 5)
  else if hi < 16 then mid != 1 && mid != 4
  else mid != 2 && mid != 3

def reads (i j k : ℕ) :=
  let a := masks i
  let b := masks j
  let c := masks k
  decide (a.1.val + b.1.val + c.1.val ≠ 2 ∧ a.2.val + b.2.val + c.2.val ≠ 2)

def test (i j k : ℕ) := !(reads (i / 2) (j / 2) (k / 2)) || outside (i / 2) (j / 2) (k / 2)

set_option maxHeartbeats 16000000 in
theorem external : layer.all (fun u =>
    layer.all (WordCheck.compareRows layer (testBit test) u)) = true := by
  iterate 40
    refine WordCheck.checkHead (by decide +kernel) ?_
  rfl

end Shannon.Axial.Cusp

/-!
## Prices on the two initial arms

The ordinary parts have the same sizes on the two arms. In the
marked part the first arm has six tips and the second has two.
-/

noncomputable section
namespace Shannon.Axial.Cusp
open Tensor Target FiniteTree
open Words (bit)

def table : Base.ArmTable where
  rows := leaves
  test := inside
  valid := by decide +kernel
  pad := by decide +kernel
  pairs := internal
  distinct := by decide +kernel
  proper i := by
    simp [inside, Words.rainbow]
    omega

variable {v a b c : ℝ} {l m n : List ℕ} {V : Global cap} {hv : 0 < v}

private structure Part (V : Global cap) (hv : 0 < v) (l : List ℕ) (a : ℝ) : Prop where
  pos : 0 < a
  bound : Bound V (table.frame hv) l a

private lemma Part.add (A : Part V hv l a) (B : Part V hv m b)
    (f : Fits inside Seven.sumModel ![l, m] :=
      by unfold Fits Seven.sumModel; decide +kernel) :
    Part V hv (l ++ m) (a + b) :=
  ⟨add_pos A.pos B.pos, sum_node A.pos B.pos.le f A.bound B.bound⟩

private lemma Part.tri (A : Part V hv l a) (B : Part V hv m a) (C : Part V hv n c)
    (f : Fits inside ternary ![l, m, n] :=
      by unfold Fits ternary C3; decide +kernel) :
    Part V hv (l ++ m ++ n) (K V a a c) :=
  ⟨Base.terminal_pos V A.pos, three_node ternary A.pos f A.bound B.bound C.bound⟩

private lemma Part.pair (A : Part V hv l a) (B : Part V hv m b)
    (f : Fits inside ordered ![l, m] :=
      by unfold Fits ordered S2; decide +kernel) :
    Part V hv (l ++ m) (S V a b) :=
  ⟨sp V B.pos, two_node ordered A.pos f A.bound B.bound⟩

variable (V) (hv)

private lemma single (i n : ℕ) (hn : 0 < n := by decide)
    (h : (i, n) ∈ leaves.map (fun r => (r.1, r.2.length)) ∧ bit i = 1 := by decide +kernel) :
    Part V hv [i] n :=
  ⟨by positivity, by simpa [h.2] using table.count hv V i n hn h.1⟩

private lemma doubled (i n : ℕ) (hn : 0 < n := by decide)
    (h : (i, n) ∈ leaves.map (fun r => (r.1, r.2.length)) ∧ bit i = 0 := by decide +kernel) :
    Part V hv [i] (n * v) :=
  ⟨by positivity, by simpa [h.2] using table.count hv V i n hn h.1⟩

def light (v : ℝ) := 64 + K V (32 * v) (32 * v) (4 * v)
def p (v : ℝ) := S V (light V v) (40 * v + K V (32 + 4 * v) (32 + 4 * v) 6)
def q (v : ℝ) := S V (light V v) (24 + 48 * v + K V 20 20 2)

private lemma arms : Part V hv west (p V v) ∧ Part V hv east (q V v) := by
  have w := (single V hv 16 64).add ((doubled V hv 19 32).tri
    (doubled V hv 21 32) (doubled V hv 23 4))
  have e := (single V hv 32 64).add ((doubled V hv 35 32).tri
    (doubled V hv 37 32) (doubled V hv 39 4))
  have a := (single V hv 26 32).add (doubled V hv 27 4)
  have b := (single V hv 28 32).add (doubled V hv 29 4)
  have s := (doubled V hv 25 40).add (a.tri b (single V hv 30 6))
  have t := ((single V hv 40 24).add (doubled V hv 41 48)).add
    ((single V hv 42 20).tri (single V hv 44 20) (single V hv 46 2))
  have r := w.pair s
  have u := e.pair t
  norm_num at r u
  exact ⟨r, u⟩

def price (v : ℝ) : ℕ → ℝ
  | 8 | 12 | 17 | 19 => p V v
  | 16 | 20 | 9 | 11 => q V v
  | 10 | 18 => 10
  | 13 | 21 => 12
  | 14 | 22 => 1
  | _ => 11

include hv in
theorem section_price (g : ℕ) (hg : g ∈ groups) :
    Region.Has V (host (Base.graph v)) (table.slice (source g)) (price V v g) := by
  have h : Part V hv (source g) (price V v g) := by
    obtain ⟨w, e⟩ := arms V hv
    have z := single V hv 0 11
    have i := single V hv 2 12
    have j := single V hv 4 10
    have k := single V hv 6 10
    have l := single V hv 8 1
    have m := single V hv 10 1
    norm_num at z i j k l m
    simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
    repeat' rcases hg with rfl | hg
    all_goals first | exact w | exact e | exact i | exact j | exact k | exact l | exact m | exact z
  exact table.inside hv V h.pos h.bound

end Shannon.Axial.Cusp
end

/-!
## Translations of the eleven centers

Every exclusion involves at least one center. Move the sum of the
translations to that center. The first six groups in the table are
exactly the translates needed for this test.
-/

namespace Shannon.Axial.Cusp
open Words (bit)

def shift (g : ℕ) : Shift := (Ternary.digit (offset g) 0, -Ternary.digit (offset g) 1)

def vector (a : Shift) : Shift := (a.1, -a.2)

def layout : Base.Layout where
  rows := layer
  test := test
  valid := by decide +kernel
  pad := by decide +kernel
  pairs := external

lemma listed {g i w} (hg : g ∈ groups) (hi : i ∈ source g) (hw : table.Listed i w) :
    layout.Listed (2 * g + i % 2) (move g w) := by
  obtain ⟨l, hl, hw⟩ := hw
  refine ⟨(copy g (i % 2)).2, ?_, ?_⟩
  · change copy g (i % 2) ∈ layer
    apply List.mem_flatMap.mpr
    refine ⟨g, hg, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
  · unfold copy
    refine List.mem_flatMap.mpr ⟨(i, l), hl, ?_⟩
    simp only [hi, and_self, ite_true]
    exact List.mem_map.mpr ⟨w, hw, rfl⟩

theorem translated : ∀ g ∈ groups, ∀ r ∈ leaves, r.1 ∈ source g → ∀ w ∈ r.2, ∀ k,
    Base.point (move g w) k = Base.move (vector (shift g)) (Base.point w) k := by
  decide +kernel

def paths (i : Role) : List ℕ :=
  if i = 0 then [0] else if left i then [8, 9, 10, 11, 12, 13, 14] else [16, 17, 18, 19, 20, 21, 22]

lemma paths_mem : ∀ i, ∀ g ∈ paths i, g ∈ groups := by decide

lemma transfer : ∀ g ∈ groups, ∀ d : Fin 6, g = 0 ∨ d = 0 →
    g + d.val ∈ groups ∧ source (g + d.val) = source g ∧ masks (g + d.val) = masks g ∧
      shift (g + d.val) = shift g + shift d.val := by decide +kernel

theorem exclusions : ∀ i j k a, allow i j k a = false →
    ∃ d e f : Fin 6, (i = 0 ∨ d = 0) ∧ (j = 0 ∨ e = 0) ∧ (k = 0 ∨ f = 0) ∧
      shift d.val + shift e.val + shift f.val = a ∧
      ∀ r ∈ paths i, ∀ s ∈ paths j, ∀ t ∈ paths k,
        outside (r + d.val) (s + e.val) (t + f.val) = false := by
  simp only [Prod.forall]
  decide +kernel

end Shannon.Axial.Cusp
