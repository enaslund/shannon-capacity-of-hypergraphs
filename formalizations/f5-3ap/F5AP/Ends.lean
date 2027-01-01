module

public import F5AP.Letters
public import F5AP.Grid

/-!
# The terminal two-position order

The order below works simultaneously for both eleven-letter return
blocks and for all three transfer sizes. First take 18 whole columns.
Next peel 198 ordinary points and the other three columns with their
six lines. The final 34 points may be cut after 0, 1 or 34 of them.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five.Refined.Ends
open Tensor Rect

def tip : Boxes := [([46,113],cont),([97],[93,85,27,118,99,29])]
def late (w : List ℕ) : Boxes := [(w,stop)] ++ tip
def j0 := late Wend
def js := late oneEnd.flatten

def move : Boxes :=
  [([27,75],[16,29,93,118]),([29],[16,27,29,75,85,93,99]),
   ([85,93,99],[29,85,93,99,118]),([107],[29,93]),([118],[99])]
def lastMove : Boxes := [([26],[16])]
def j33 := move ++ j0
def j34 := lastMove ++ j33
def jBoth := j0 ++ js
def jMore := move ++ jBoth
def jAll := lastMove ++ jMore

def early : Boxes := [(cold.flatten,free),(hot,cont)]

def above : List ℕ := [12,32,101,0,11,44,1,66,94,84,33,102,15,54,26,60,107,3]
def bottom : List ℕ := [16,20,27,29,46,49,75,85,93,97,99,110,113,118]
def rows : List ℕ :=
  [0,1,3,4,5,11,12,15,16,20,23,24,26,27,28,29,32,33,39,44,46,49,51,
   54,56,60,62,66,74,75,77,78,81,84,85,90,93,94,97,98,99,100,101,102,104,107,
   110,111,113,118,120,121,123]

def remainder : Grid.Plan :=
  [([12],93),([32],93),([101],93),([11],93),([90],93),([0],93),([44],93),
   ([1],93),([66],93),([94],93),([84],93),([33],93),([15],93),([54],93),
   ([102],93),([26],93),([60],93),([118],93),([12],85),([32],85),([101],85),
   ([11],85),([90],85),([0],85),([44],85),([1],85),([66],85),([94],85),
   ([84],85),([33],85),([15],85),([54],85),([102],85),([26],85),([60],85),
   ([107],85),([3],85),([27],85),([20],85),([75],85),([49],85),([110],85),
   ([118],85),([12],27),([32],27),([101],27),([11],27),([90],27),([0],27),
   ([44],27),([1],27),([66],27),([94],27),([84],27),([33],27),([15],27),
   ([54],27),([93],27),([102],27),([26],27),([60],27),([85],27),([107],27),
   ([3],27),([27],27),([20],27),([75],27),([49],27),([99],27),([110],27),
   ([118],27),([12],75),([32],75),([101],75),([11],75),([90],75),([0],75),
   ([44],75),([1],75),([66],75),([94],75),([84],75),([33],75),([15],75),
   ([54],75),([93],75),([102],75),([26],75),([60],75),([85],75),([107],75),
   ([3],75),([27],75),([20],75),([75],75),([49],75),([99],75),([110],75),
   ([118],75),([12],118),([32],118),([101],118),([11],118),([90],118),([0],118),
   ([44],118),([1],118),([66],118),([94],118),([84],118),([33],118),([15],118),
   ([54],118),([102],118),([26],118),([60],118),([107],118),([3],118),([118],118),
   ([11],20),([12],20),([32],20),([101],20),([11],49),([12],49),([32],49),
   ([101],49),([12],99),([32],99),([101],99),([11],110),([12],110),([32],110),
   ([101],110),([12],29),([32],29),([101],29),([11],29),([90],29),([0],29),
   ([44],29),([20],93),([49],93),([20],118),([49],118),([110],118),([29],118),
   ([16,90,44,118],20),([49],20),([0],20),([20],20),([66],20),([1,102,78,54],20),([3],20),
   ([15],20),([26],20),([60],20),([75],20),([85],20),([93],20),([29],20),
   ([94],20),([27],20),([84],20),([33],20),([99],20),([107],20),([110],20),
   ([16,90,44,118],49),([49],49),([0],49),([20],49),([66],49),([1,102,78,54],49),([3],49),
   ([15],49),([26],49),([60],49),([75],49),([85],49),([93],49),([29],49),
   ([94],49),([27],49),([84],49),([33],49),([99],49),([107],49),([110],49),
   ([12],16),([32],16),([101],16),([11],16),([90],16),([0],16),([44],16),
   ([1],16),([66],16),([94],16),([84],16),([33],16),([15],16),([54],16),
   ([93],16),([102],16),([99],16),([11],99),([90],99),([0],99),([44],99),
   ([1],99),([66],99),([94],99),([84],99),([33],99),([15],99),([54],99),
   ([102],99),([26],99),([60],99),([16,90,44,118],110),([49],110),([0],110),([20],110),
   ([66],110),([1,102,78,54],110),([3],110),([15],110),([26],110),([60],110),([75],110),
   ([85],110),([93],110),([29],110),([94],110),([27],110),([84],110),([33],110),
   ([99],110),([107],110),([110],110),([1],29),([66],29),([94],29),([84],29),
   ([33],29),([15],29),([54],29),([102],29),([26],29),([60],29),([118],29),
   ([3],93),([110],93),([60],16),([85],16),([107],16),([3],16),([118],16),
   ([107],99),([3],99),([27],99),([20],99),([75],99),([49],99),([110],99),
   ([20],29),([49],29),([20],16),([49],16),([110],16),([3],29),([110],29)]

private def moved := Grid.cells
  [3391,3493,3641,3652,3654,3700,3710,3718,9391,9404,9468,9493,10710,10718,10724,10743,11710,11718,11724,
   11743,12460,12468,12474,12493,13404,13468,14849,3404,3468,3724,10654,11654,12404]

def rest := Grid.area remainder
def g34 := (pts cold.flatten ×ˢ pts above) ∪ rest
def g33 := g34 ∪ set lastMove
def g0 := g33 ∪ set move

set_option maxRecDepth 2048
variable {T : Graph} {v : Global T} {d k p : ℕ} (K : Lines v d k p)

set_option maxHeartbeats 4000000 in
lemma small : Front (K.room.prod K.room) rest (set jAll) ((267*k+6*p)*k) :=
  Grid.front K rows bottom remainder (grid jAll) 267 6 (by decide +kernel)

lemma pairEq : g0 = set early := by
  rw [g0,g33,g34,rest,← Grid.area_rect,Rect.set,Rect.set,← Grid.area_append,← Grid.area_append,
    ← Grid.area_append]
  exact Grid.equate (by decide +kernel)

lemma first : Front (K.room.prod K.room) g34 (set jAll)
    ((23*k+2*p)*(18*k)+(267*k+6*p)*k) := by
  have h := K.toScale.front (l := above) (t := bottom) (by decide +kernel)
  refine ((h.prepend (Y := pts rows) (cold_pay K)).shrink ?_).cons (small K)
  rw [rest,Rect.set,← Grid.area_append,← Grid.area_rect]
  exact Grid.subset (by decide +kernel)

lemma middle : Front (K.room.prod K.room) (set lastMove) (set jMore) (k*k) := by
  refine .one ?_ ?_
  · rw [lastMove,single]
    exact (by simpa using K.toScale.plain [26] (by decide) :
      K.room.Pays (pts [26]) k).prod (by simpa using K.toScale.plain [16] (by decide))
  · rw [← Rect.append]
    exact apart (by decide +kernel)

lemma moved_front : Front (K.room.prod K.room) (set move) (set jBoth) (33*k*k) := by
  have h := Grid.front K rows bottom moved (grid jBoth) 33 0 (by decide +kernel)
  rw [Grid.equate (l := moved) (r := grid move) (by decide +kernel),zero_mul,add_zero] at h
  exact h

lemma second : Front (K.room.prod K.room) g33 (set jMore)
    ((23*k+2*p)*(18*k)+(267*k+6*p)*k+k*k) := by
  have h := first K
  rw [jAll,Rect.append] at h
  exact h.cons (middle K)

lemma all : Front (K.room.prod K.room) g0 (set jBoth)
    ((23*k+2*p)*(18*k)+(267*k+6*p)*k+k*k+33*k*k) := by
  have h := second K
  rw [jMore,Rect.append] at h
  exact h.cons (moved_front K)

end Shannon.Five.Refined.Ends

/-!
## Interleaving the two possible last marks

Read each band as separate columns with the penultimate letter marked.
Between the bands take the whole ordinary list followed by a single
mark in the final position. There are 33 columns of weight two and
two columns of weight 36.
-/

namespace Shannon.Five.Refined.Ends
open Tensor Rect

def band0 : List ℕ := [67,49,15,16,32,71,101,1,3,75,54,56,50,20]
def band1 : List ℕ := [97,98,104,0,66,99,107,111,84,26,110,90,93,102]
def band2 : List ℕ := [70,113,74,11,39]
def columns (l : List ℕ) : Boxes := l.map fun i => (endN,[i])

def interlace : Boxes :=
  columns band0 ++ [(V,[53])] ++ columns band1 ++ [(V,[25])] ++ columns band2

def center : Boxes := [(endN,band0++band1++band2),(V,endN)]
def ordinary : Boxes := [(V,V)]

variable {T : Graph} {v : Global T} {d k p : ℕ} (K : Lines v d k p)

set_option maxHeartbeats 2000000 in
lemma center_order : Order (K.room.prod K.room) (Rect.set center)
    ((pts V ×ˢ pts V) ∪ Rect.set jAll) (138*k*k) := by
  have r := Rect.order K.toScale (l := interlace) (t := ordinary ++ jAll) (by decide +kernel)
  rw [Rect.eq (l := interlace) (t := center) (by decide +kernel),
    Rect.append,ordinary,single] at r
  exact r

lemma forward : Apart (Rect.set early) (Rect.set center) (Rect.set center ∪ (pts V ×ˢ pts V)) := by
  rw [← single,← Rect.append]
  exact apart (by decide +kernel)

lemma backward : Apart (Rect.set center) (Rect.set jAll) (pts V ×ˢ pts V) := by
  rw [← single]
  exact apart (by decide +kernel)

lemma same0 : Apart (Rect.set center) (Rect.set j0) (Rect.set j34) :=
  apart (by decide +kernel)

lemma same33 : Apart (Rect.set center) (Rect.set j33) (Rect.set j33) :=
  apart (by decide +kernel)

lemma tailB : Rect.set j34 ⊆ Rect.set jAll := Rect.subset (by decide +kernel)

lemma tailS : Rect.set js ⊆ Rect.set jAll := Rect.subset (by decide +kernel)

lemma tail0 : Rect.set j0 ⊆ Rect.set j33 := by
  rw [j33,Rect.append]
  exact Set.subset_union_right

lemma tail33 : Rect.set j33 ⊆ Rect.set j34 := by
  rw [j34,Rect.append]
  exact Set.subset_union_right

end Shannon.Five.Refined.Ends

/-!
## Moving terminal pairs to the return pass

Use the single-return list if there is just one possible earlier mark.
Otherwise transfer zero, 33, or 34 pairs across the cut.
-/

namespace Shannon.Five.Refined
open Tensor Rect Ends

variable {T : Graph} {v : Global T} {d k p u : ℕ} (K : Lines v d k p)

namespace Ends

lemma tip_pay : (K.room.prod K.room).Pays (Rect.set tip) (22*k*k) := by
  have h := (K.toScale.plain [46,113] (by decide)).prod (K.toScale.plain cont (by decide +kernel))
  have g := (K.toScale.plain [97] (by decide)).prod
    (K.toScale.plain [93,85,27,118,99,29] (by decide))
  rw [tip,Rect.cons,Rect.box,single]
  convert h.add g (checked (by decide)).fst (checked (by decide)).fst using 1
  simp only [cont,List.length_cons,List.length_nil]
  ring

lemma late_pay {w : List ℕ} {a : ℕ} (h : K.room.Pays (pts w) a) :
    (K.room.prod K.room).Pays (Rect.set (late w)) (a*(3*k)+22*k*k) := by
  rw [late,Rect.append,single]
  have t : Rect.set tip ⊆ (Set.univ : Set Tri) ×ˢ pts cont := by
    rw [tip,Rect.cons,Rect.box,single]
    exact Set.union_subset (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)
      (Set.prod_mono (Set.subset_univ _) (pts_sub (by decide)))
  exact (h.prod (K.toScale.plain stop (by decide))).add (tip_pay K)
    ((checked (ys := stop) (xs := stop) (zs := cont) (by decide)).snd.mono
      Set.Subset.rfl Set.Subset.rfl t)
    ((checked (ys := stop) (xs := cont) (zs := cont) (by decide)).snd.mono Set.Subset.rfl t t)

end Ends

inductive Move
  | normal | few | more | single
  deriving DecidableEq

namespace Move

def front : Move → Set (Tri × Tri)
  | more => g34
  | few => g33
  | _ => g0

def back : Move → Set (Tri × Tri)
  | more => Rect.set j34
  | few => Rect.set j33
  | single => Rect.set js
  | normal => Rect.set j0

def g (k p : ℕ) : Move → ℕ
  | more => 198*k*k+(23*k+2*p)*(21*k)
  | few => 199*k*k+(23*k+2*p)*(21*k)
  | _ => 232*k*k+(23*k+2*p)*(21*k)

def j (k p u : ℕ) : Move → ℕ
  | more => priceEnd k u*(3*k)+56*k*k
  | few => priceEnd k u*(3*k)+55*k*k
  | single => (27*k+p)*(3*k)+22*k*k
  | normal => priceEnd k u*(3*k)+22*k*k

lemma front_sub (i : Move) : i.front ⊆ Rect.set early := by
  rw [← pairEq]
  cases i <;> simp only [front,g0,g33] <;> grind

lemma cut (h : Eleven K u) (i : Move) :
    Cut (K.room.prod K.room) i.front i.back (i.g k p) (i.j k p u) := by
  have a := late_pay K (h.payEnd K)
  have r : Rect.set j0 ⊆ Rect.set jBoth := by rw [jBoth,Rect.append]; exact Set.subset_union_left
  have b := ((moved_front K).shrink r).before a
  rw [← Rect.append] at b
  have s : Rect.set j33 ⊆ Rect.set jMore := by
    rw [j33,jMore,Rect.append,Rect.append]
    exact Set.union_subset_union Set.Subset.rfl r
  have c := ((middle K).shrink s).before b
  rw [← Rect.append] at c
  cases i with
  | normal =>
    convert ((Ends.all K).shrink r).cut a using 1 <;> try rfl
    unfold g
    ring
  | few =>
    convert ((Ends.second K).shrink s).cut b using 1 <;> first | rfl | unfold g; ring | unfold j; ring
  | more =>
    convert ((Ends.first K).shrink tailB).cut c using 1 <;> first | rfl | unfold g; ring | unfold j; ring
  | single =>
    have z : Rect.set js ⊆ Rect.set jBoth := by rw [jBoth,Rect.append]; exact Set.subset_union_right
    convert ((Ends.all K).shrink z).cut (late_pay K (oneEnd_pay K)) using 1 <;> try rfl
    unfold g
    ring

end Move
end Shannon.Five.Refined
