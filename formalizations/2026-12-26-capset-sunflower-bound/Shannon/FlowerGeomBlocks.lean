module

public import Shannon.FlowerGeomTree

@[expose] public section

/-!
# The two six-position restrictions

The first has the four-role shell quotient. In the second we distinguish
the first bit, then the second, leaving a seven-word graph on four bits.
All four prices refer to the actual induced graphs, so the same prices
may be used in other decompositions of a larger product.
-/

noncomputable section
namespace Shannon.Flower.Mask
open Tensor Target Schedule
open Shannon.Flower.Mask.Tree (one ord add)
set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

def first : List ℕ := [1,2,4,8,16,32]
def last := Seeds.third.map (63 ^^^ ·)
def odd := first ++ [63] ++ Seeds.third ++ last

def fiveOdd := Tree.signed (.row [2,4,8,16,32])
  (.row [52,42,38,28,26]) (.row [56,50,44,22,14])

def side := ord (ord (.row [58,54]) (one 46))
  (add (one 34) (ord (one 30) (.row [6,10,18])))

def four : List ℕ := [12,20,24,36,40,48,60]
def five := side.masks ++ four
def even := fiveOdd.masks.map (· ||| 1) ++ five

variable {T : Graph} (V : Global T)

def P := V.val (block odd (by decide))
def Q := V.val (block even (by decide))
def B := V.val (block five (by decide))
def W := V.val (block four (by decide))

lemma p_odd : shellCost V 6 1 10 ≤ P V := by
  have a := row V (fun i => show 0 < unit i from one_pos) (l := first) (by decide +kernel)
  have b := single V (w := unit) (x := 63) one_pos
  have c := row V (fun i => show 0 < unit i from one_pos) (l := Seeds.third) (by decide +kernel)
  have d := row V (fun i => show 0 < unit i from one_pos) (l := last) (by decide +kernel)
  have e := (a.shell b c d (by decide +kernel)).bound (by decide)
  have h : (first.map unit).sum = 6 := by norm_num [first,unit]
  have k : (Seeds.third.map unit).sum = 10 := by norm_num [Seeds.third,unit]
  have l : (last.map unit).sum = 10 := by norm_num [last,Seeds.third,unit]
  rw [h,k,l] at e
  exact e

lemma five_odd : Pay V unit fiveOdd.masks (5*A V 1 1 1) := by
  have h := fiveOdd.sound V (fun i => show 0 < unit i from one_pos) (by decide +kernel)
  rw [← A_mul V (by norm_num : (0:ℝ) ≤ 5)]
  norm_num [fiveOdd,Tree.eval,unit] at h ⊢
  exact h

lemma p_even : S V (5*A V 1 1 1) (B V) ≤ Q V := by
  have a := (five_odd V).lift (u := unit) 62 1 one_pos (by decide +kernel) (by simp [unit])
  rw [one_mul] at a
  exact (a.ord (whole V (b := five) (by decide)) (by decide +kernel)).bound (by decide)

lemma p_five : S V (G V) (W V) ≤ B V := by
  have a := side.sound V (fun i => show 0 < unit i from one_pos) (by decide +kernel)
  have he : side.eval V unit = G V := by norm_num [side,Tree.eval,one,unit,G]
  rw [he] at a
  exact (a.ord (whole V (b := four) (by decide)) (by decide +kernel)).bound (by decide)

lemma p_prime : A V 1 (P V) (Q V) ≤ S V 1 1 ^ 6 := by
  have h := (single V (w := unit) (x := 0) one_pos).signed
    (whole V (b := odd) (by decide)) (whole V (b := even) (by decide))
    (empty_center (by decide +kernel))
  have h' := h.cube 6 unit (fun _ => one_pos) (by decide +kernel) (by simp [digits,unit])
  have he : cost V unit 0 6 = S V 1 1 ^ 6 := by simp [cost,unit]
  rw [he] at h'
  exact h'

end Shannon.Flower.Mask
