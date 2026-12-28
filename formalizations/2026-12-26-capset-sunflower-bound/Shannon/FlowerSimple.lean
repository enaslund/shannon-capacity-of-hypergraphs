module

public import Shannon.FlowerSources
public import Shannon.FlowerTerminal

@[expose] public section

/-!
# Short comparisons and mixed signed products

A product program either loads a source or joins two earlier offers,
optionally exchanging both pairs of arms first. Its indices count back
from the most recent offer. Reading past the start uses the prime offer.
-/

namespace Shannon.Flower.Wide
open Tensor Target

structure Mixed where
  tape : List ℕ
  direct : Bool
  tag : ℕ
  code : ℕ

namespace Mixed
variable (b : Book) (l : List Offer)

def read (i : ℕ) := l[i]?.getD b.prime

def push (k : ℕ) :=
  let j := gates (k/4)
  let p := read b l (j 0)
  let q := read b l (j 1)
  let out := if k%4 = 0 then b.source (k/4) else if k%4 = 1 then
    p.join q b (j 2) else (p.flip.join q.flip b (j 2)).flip
  out :: l

def price (f : Mixed) :=
  let z := read b (f.tape.foldl (push b) []) 0
  let g := gates f.code
  if f.direct then z.direct b f.tag g else z.face b (g 0)

end Mixed

inductive Quick where
  | compare (i j : ℕ)
  | unit (j : ℕ)
  | second (i : ℕ)
  | arms (i : ℕ)
  | sum (j : ℕ)
  | four (triple : Bool) (i j k code : ℕ)
  | signed (src j : ℕ)
  | lift (src i code : ℕ)
  | single (i j code : ℕ)
  | prime (f : End)
  | shuffle (i code : ℕ) (f : End)
  | mixed (f : Mixed)

def Quick.price (b : Book) : Quick → Quote
  | .compare i j => b.sun j (b.point (b.tx i)) (b.rebate i)
  | .unit j => b.sun j 1 1 * b.inv 3
  | .second i => b.intercept i
  | .arms i => b.ay i + b.az i
  | .sum j => b.sun j b.five (b.point 4) * b.inv 1
  | .four triple i j k code => b.wPrice triple i j k (gates code) * b.inv 4
  | .signed src j => (b.source src).tri b j
  | .lift src i code => ((b.source src).step b i (gates code)).tri b (word 12 code 2)
  | .single i j code => ((b.single i (gates code)).flip.step b j (gates code 4)).arm
  | .prime f => f.quote b b.prime
  | .shuffle i code f => f.quote b (b.single i (gates code))
  | .mixed f => f.price b

namespace Panel
variable {b : Book} (M : Panel b)

private lemma read {l : List Offer} (h : ∀ p ∈ l, M.Covers p 1) (i : ℕ) :
    M.Covers (Mixed.read b l i) 1 := by
  unfold Mixed.read
  cases e : l[i]? with
  | none => exact M.prime.covers
  | some p => exact h p (List.mem_of_getElem? e)

private lemma tape (t : List ℕ) {l : List Offer} (h : ∀ p ∈ l, M.Covers p 1) :
    ∀ p ∈ t.foldl (Mixed.push b) l, M.Covers p 1 := by
  induction t generalizing l with
  | nil => exact h
  | cons k t ih =>
    apply ih
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · split
      · exact (M.source _).covers
      split
      · exact (M.read h _).join_unit (M.read h _) _
      · exact ((M.read h _).flip.join_unit (M.read h _).flip _).flip
    · exact h _ hp

lemma mixed (f : Mixed) : M.L (f.price b) 1 := by
  have t := M.read (M.tape f.tape (l := []) (by simp)) 0
  unfold Mixed.price
  dsimp only
  split
  · exact t.direct _ _
  · exact t.face _

lemma quick (q : Quick) : M.L (q.price b) 1 := by
  cases q with
  | compare i j => exact (M.sun j (M.x i) (M.y i)).mono (M.t i).unit.le
  | unit j =>
    exact ((M.sun j M.one M.one).mul M.sigmaInv).mono
      (mul_inv_cancel₀ (Axial.sp M.V zero_lt_one).ne').le
  | second i => exact (M.intercept i).mono ((div_le_one (M.t i).yp).mpr (M.t i).py)
  | arms i => exact (M.plus (M.ay i) (M.az i)).mono (M.s i).arms
  | sum j =>
    exact (((M.sun j M.fiveUnit M.fivePos).mono M.g.hQ).mul M.qInv).mono
      (mul_inv_cancel₀ (zero_lt_one.trans_le M.g.pQ).ne').le
  | four triple i j k code =>
    exact ((M.wPrice triple i j k (gates code)).mul M.bInv).mono
      (mul_inv_cancel₀ (zero_lt_one.trans_le M.g.pB).ne').le
  | signed src j => exact (M.source src).covers.tri j
  | lift src i code => exact ((M.source src).covers.step i (gates code)).tri _
  | single i j code => exact ((M.single i (gates code)).covers.flip.step j (gates code 4)).arm
  | prime f => exact M.prime.covers.quote f
  | shuffle i code f => exact (M.single i (gates code)).covers.quote f
  | mixed f => exact M.mixed f

end Panel
end Shannon.Flower.Wide
