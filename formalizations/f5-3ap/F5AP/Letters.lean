module

public import F5AP.Order
public import F5AP.Quotients

/-!
# The letters of the refined period

Use the orders from the marker construction when the same support
occurs in both rows. Brackets of four points are listed in the order
of their nonzero line parameters.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five.Refined

/-! Two ordinary positions and their bands. The first uses R, M, V,
the second uses V, N, L. -/

def R : List ℕ :=
  [40,20,64,36,11,13,67,16,83,27,0,41,73,92,88,90,51,52,75,98,37,85,101,
   28,30,19,77,39,10,100,103,111,17,24,121,91]
def M : List ℕ := [53,2]
def rg : List ℕ := [100,103,111,17,24,121,91]
def rX : List (List ℕ) :=
  [[10],[41],[116],[71],[111],[92],[37],[61],[76],[7],[81],[66],
   [117],[26],[72],[85],[86],[43],[28],[73],[93],[3,108,88,68]]
def rY : List ℕ := [63]
def rZ : List ℕ := [97,65,30,95,40,55,100,38,103,20,120]

def V : List ℕ :=
  [74,55,89,10,113,61,49,21,104,68,48,93,123,116,31,71,90,12,97,58,114,85,3,
   40,42,73,117,62,14,44,7,66,81,86,118,120]
def N : List ℕ := [69,41]
def L : List ℕ :=
  [5,25,111,14,39,37,92,108,23,34,9,45,80,102,83,84,87,124,26,77,123,13,33,
   70,85,95,15,22,54,72,74,98,64,11,31,35]
def vg : List ℕ := [44,7,66,81,86,118,120]
def vX : List (List ℕ) :=
  [[14],[48],[124],[83],[86],[71],[18],[54],[26],[114],[70],[98],
   [94],[37],[57],[64],[121],[85],[42],[45],[31],[1,23,15,12]]
def vY : List ℕ := [110]
def vZ : List ℕ := [118,74,55,84,96,3,6,33,25,88,66]

/-! The first upper position, either unrestricted or with a nonzero first digit. -/

def iR : List ℕ :=
  [5,110,29,1,101,103,32,73,17,6,106,38,115,55,41,56,114,107,67,86,57,42,65,
   18,90,93,109,4,76,50,20,53,91,63,2,100]
def iM : List ℕ := [37,88]
def iG : List ℕ := [4,76,50,20,53,91,63,2,100]
def iV : List ℕ :=
  [74,55,89,10,113,61,49,104,21,68,48,93,31,123,12,71,97,116,58,81,90,44,66,
   85,114,120,3,7,40,42,117,118,73,86,62,14]

def sR : List ℕ :=
  [118,88,36,45,41,71,72,47,51,83,58,114,123,46,55,63,99,57,86,40,73,94,34,
   37,115,107,91,44,110,105,102,76,50,117,54,124]
def sM : List ℕ := [39,31]
def sG : List ℕ := [105,102,76,50,117,54,124]
def sV : List (List ℕ) :=
  [[44],[114],[113],[119],[41],[47],[32],[100],[117],[112],[48],[85],
   [62],[64],[84],[58],[120],[124],[33],[34],[56],[73],[75],[76],
   [59],[70],[74],[78],[81],[93],[52],[63],[80,86,92,98]]

/-! The three-marker position. -/

def headStar : List ℕ :=
  [42,110,66,116,87,22,38,73,10,44,70,112,49,59,95,105,54,81,15,72,111,48,57,
   65,24,94,118]
def mStar : List ℕ := [96,117,8]
def vStar : List ℕ :=
  [47,84,61,52,15,93,100,79,99,33,77,109,12,21,68,123,7,19,53,116,83,90,97,
   113,2,11,38,75,103,106,112,9,40,69,71,105]

/-! The pivot. A is in the closing order. -/

def B : List ℕ := [111,20,94,12,50,62,32,104,10,34,80,101,55,56,19,28,13]
def C : List ℕ :=
  [15,91,84,3,43,107,16,58,0,26,53,97,22,71,75,52,66,124,25,95,120,18,24,
   61,81,2,33,40,67,112,39,118,21,72,73,29]
def A : List ℕ := [20,78,96,83,47,14,63,4,35,13,70,88,90,101,111]
def zStar : List (List ℕ) :=
  [[52],[53],[76],[73],[124],[95],[72],[91],[45],[43],[33],[39],
   [49],[61],[66],[75],[85],[40],[119],[120],[11],[30],[71],[94],
   [102],[69],[3],[54],[100],[107],[114],[112],[36,64,87,110],[48]]
def D : List (List ℕ) :=
  [[3],[8],[17],[96],[2],[30],[81],[99],[58],[92],[112],[119],
   [122],[5],[108],[25],[31],[107],[43],[84,85,91,97]]
def transition : List ℕ :=
  [15,91,84,3,43,107,16,58,0,26,29,52,53,97,120,22,61,71,18,66,72,75,81,
   2,21,25,112,124,118]
def leave : List ℕ := [84,96,6,33,25]
def carry : List ℕ := [66,3,74,118,88,55]

/-! The last two positions. -/

def endR : List ℕ :=
  [1,106,45,22,122,124,28,69,13,2,102,34,53,52,59,71,74,23,16,37,51,38,61,
   14,63,20,82,86,87,89,97,100,105,103,111,121]
def endM : List ℕ := [41,92]
def endN : List ℕ := [53,25]
def endFront : List ℕ :=
  [12,32,118,16,41,44,99,110,0,36,11,27,87,86,101,33,84,35,92,56,75,18,66,
   15,42,22,100,38,52]
def endTail : List ℕ := [51,54,4,94,77,85,109]
def endEarly : List ℕ :=
  [110,12,42,0,122,32,86,60,101,64,52,41,15,18,92,5,16,77,44,75,99,96,65,
   38,22]
def endLate : List (List ℕ) := [[98],[3],[70],[39],[104],[106],[11,94,47,100],[28],[93]]
def endL := endFront ++ endTail

end Shannon.Five.Refined

/-!
## Prices of the return lists and pivot blocks

All three eleven-letter blocks use the same lower price. The line
price in the preceding blocks is also common to all positions.
-/

namespace Shannon.Five.Refined
open Tensor

variable {T : Graph} {v : Global T} {d k p u t : ℕ} (K : Lines v d k p)

structure Eleven (K : Lines v d k p) (u : ℕ) : Prop where
  first : K.room.Pays (pts Eight.before) u
  back : K.room.Pays (pts Eight.back) u
  last : K.room.Pays (pts Eight.last) u

def frontH : List (List ℕ) :=
  [[40],[24],[17],[20],[121],[91],[98],[16,118,90,67],[73],[19],[111],[10],
   [75],[37],[88],[11],[39],[85],[13,64,110,36]]
def H := frontH.flatten ++ Eight.before
def frontW : List (List ℕ) :=
  [[88],[111],[37],[1],[31],[3],[100],[54],[33],[57],[108],[76],
   [80],[25],[104],[115],[30,58,81,109]]
def W := frontW.flatten ++ Eight.back
def frontLast : List ℕ := [56,62,5,29,90,93,94,104,84,100,39,54,11,15,3,99,98,123]
def Wend := frontLast ++ Eight.last
def oneW : List (List ℕ) :=
  [[52],[75],[88],[37],[100],[111],[23,97,46,120],[3],[78],[54],[33],[104],
   [25],[107],[31],[7],[56],[76],[81],[103],[109],[45],[12,86,35,114],[34,57,80,108]]
def firstW : List (List ℕ) :=
  [[3],[75],[78],[54],[88],[23],[29],[37],[111],[6,34,57,80],[55],[31],
   [46],[74],[76],[25],[100],[104],[58],[7],[81],[115],[12,63,114,35]]
def secondW : List (List ℕ) :=
  [[3],[52],[75],[111],[37],[74],[46],[78],[54],[100],[5],[103],
   [115],[88],[23],[31],[56],[76],[25],[104],[58],[7],[81],[12,35,63,86],
   [34,57,80,108]]
def oneEnd : List (List ℕ) :=
  [[54],[29],[118],[44],[75],[99],[24],[62],[0],[51],[23],[11],
   [74],[90],[46],[4],[102],[15],[94],[98],[111],[27],[121],[123],
   [77],[100],[93],[33,56,84,107]]
def cold : List (List ℕ) :=
  [[11],[12],[32],[16,90,44,118],[49],[101],[0],[20],[66],[1,102,78,54],[3],[15],
   [26],[60],[75],[85],[93],[29],[94],[27],[84],[33],[99],[107],
   [110]]
def Z : List ℕ :=
  [83,58,103,9,23,74,25,88,37,96,100,42,35,6,12,33,31,3,34,54,57,84,45,
   102,111,114,120,123,124]
def hot : List ℕ :=
  [12,32,101,11,90,0,44,1,66,94,84,33,15,54,93,102,26,60,85,107,3,27,20,
   75,49,99,110,118,29]
def stop : List ℕ := [46,97,113]
def cont : List ℕ := [93,85,27,75,118,16,99,29]
def free : List ℕ := [12,32,44,101,0,11,1,66,94,84,33,15,54,102,26,60,107,3,20,49,110]

def priceH (k p u : ℕ) := 17*k+2*p+u
def priceW (k p u : ℕ) := 16*k+p+u
def priceEnd (k u : ℕ) := 18*k+u

lemma Eleven.payH (h : Eleven K u) : K.room.Pays (pts H) (priceH k p u) := by
  rw [H,pts_append]
  exact (K.front frontH 17 2 (by decide +kernel)).before h.first

lemma Eleven.payW (h : Eleven K u) : K.room.Pays (pts W) (priceW k p u) := by
  have f := K.front frontW 16 1 (t := Eight.back) (by decide +kernel)
  rw [one_mul] at f
  rw [W,pts_append]
  exact f.before h.back

lemma Eleven.payEnd (h : Eleven K u) : K.room.Pays (pts Wend) (priceEnd k u) :=
  K.toScale.pref h.last (by decide +kernel) (by decide +kernel)

def changeList := transition ++ Eight.letters

lemma payChange (h : t*K.unit ≤ val v (pts Eight.letters)) :
    K.room.Pays (pts changeList) (29*k+t) :=
  K.toScale.pref (n := t) (t := Eight.letters) ⟨K.toScale.sub _,h⟩
    (by decide +kernel) (by decide +kernel)

lemma oneW_pay : K.room.Pays (pts oneW.flatten) (21*k+3*p) :=
  K.pay oneW 21 3 (by decide +kernel)

lemma firstW_pay : K.room.Pays (pts firstW.flatten) (21*k+2*p) :=
  K.pay firstW 21 2 (by decide +kernel)

lemma secondW_pay : K.room.Pays (pts secondW.flatten) (23*k+2*p) :=
  K.pay secondW 23 2 (by decide +kernel)

lemma oneEnd_pay : K.room.Pays (pts oneEnd.flatten) (27*k+p) := by
  simpa only [one_mul] using K.pay oneEnd 27 1 (by decide +kernel)

lemma cold_pay : K.room.Pays (pts cold.flatten) (23*k+2*p) :=
  K.pay cold 23 2 (by decide +kernel)

lemma D_pay : K.room.Pays (pts D.flatten) (19*k+p) := by
  simpa only [one_mul] using K.pay D 19 1 (by decide +kernel)

end Shannon.Five.Refined
