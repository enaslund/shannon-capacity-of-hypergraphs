module

public import Shannon.ContactPrices
public import Shannon.Paired

@[expose] public section

/-!
# Four signed arms on a common set of positions

Reserve positions 0 and 1 for the final pair. On each subset, keep
the two ordinary arms and two arms with a marked position. Within a
fixed physical product each bound can use its own order of positions.
-/

namespace Shannon.Axial.Chains
open Tensor Target Tangent Schedule

structure Arms where
  g : Price
  h : Price
  r : Price
  t : Price

/-- Numerical data for either a signed or a four-role starting block.
Positions 0 and 1 are reserved. The remaining positions are numbered
from 2. A singleton may use its own verified quotient. -/
structure Job where
  grid : List ℕ
  size : ℕ
  factor : ℕ → Price
  center : Price
  origin : Arms
  single : ℕ → ℕ → Price

noncomputable section
variable {T : Graph} {α : Type}

structure Input (α : Type) (b : Book) (f : Job) (M : Panel T f.grid) where
  base : Base α
  weight : ℕ → ℝ
  z : ℝ
  center : M.Valid b f.center z
  factor : ∀ j, M.Valid b (f.factor j) (weight j)
  center_arm : ∀ J, base.Arm weight M.V J none 0 z

namespace Input

variable {b : Book} {f : Job} {M : Panel T f.grid} (D : Input α b f M)

lemma positive (i : ℕ) : 0 < D.weight i := (D.factor i).pos

def Earn (J : Finset ℕ) (e : Option ℕ) (i : Fin 3) (a : Price) : Prop :=
  ∃ p, D.base.Arm D.weight M.V J e i p ∧ M.Valid b a p

structure Good (J : Finset ℕ) (a : Arms) : Prop where
  g : D.Earn J none 1 a.g
  h : D.Earn J none 2 a.h
  r : D.Earn (insert 0 J) (some 0) 1 a.r
  t : D.Earn (insert 1 J) (some 1) 1 a.t

structure Starts : Prop where
  empty : D.Good ∅ f.origin
  single : ∀ j l, D.Earn {j} none 1 (f.single j l)

variable {D} {J : Finset ℕ} {e : Option ℕ} {i : Fin 3} {a c : Price} {j : ℕ}

lemma Earn.marked (ha : D.Earn J none i a) (hj : j ∉ J) : D.Earn J (some j) i a := by
  obtain ⟨p,h,hp⟩ := ha
  exact ⟨p,Base.unmarked hj h,hp⟩

lemma Earn.append (ha : D.Earn J none i a) (hi : i ≠ 0)
    (hc : D.Earn J e (Orders.advance i) c) (hj : j ∉ J) (l : ℕ) :
    D.Earn (insert j J) e (Orders.advance i)
      (Grid.support f.grid b l (f.factor j * a) c) := by
  obtain ⟨p,h,hp⟩ := ha
  obtain ⟨q,k,hq⟩ := hc
  have v := ((D.factor j).mul hp).support hq l
  rw [ordered_value _ _ _ hq.pos] at v
  exact ⟨_,Base.append hj (D.positive j) hi h k,v⟩

lemma Earn.sum (ha : D.Earn J none i a) (hi : i ≠ 0)
    (hc : D.Earn J e (Orders.advance i) c) (hj : j ∉ J)
    (he : (if e = some j then (2 : Fin 3) else 1) = Orders.advance i) (l : ℕ) :
    D.Earn (insert j J) e (Orders.advance i)
      (Grid.support f.grid b l (f.factor j * a) (c + f.factor j * f.center)) := by
  obtain ⟨p,h,hp⟩ := ha
  obtain ⟨q,k,hq⟩ := hc
  have cen := D.center_arm J
  have r := D.factor j
  have g := hq.add (r.mul D.center)
  have v := (r.mul hp).support g l
  rw [ordered_value _ _ _ g.pos,add_comm q] at v
  exact ⟨_,Base.append_sum hj (D.positive j) hi he cen h k,v⟩

lemma next_mark {k : ℕ} {r : Price} (hg : D.Earn J none 1 a) (hh : D.Earn J none 2 c)
    (hr : D.Earn (insert k J) (some k) 1 r) (hk : k ∉ J) (hj : j ∉ J)
    (hne : k ≠ j) (x y : ℕ) :
    D.Earn (insert k (insert j J)) (some k) 1
      (Grid.support f.grid b y (f.factor j * Grid.support f.grid b x (f.factor k * a) c)
        (r + f.factor j * f.center)) := by
  rw [Finset.insert_comm]
  exact (hg.append (by decide) hh hk x).sum (by decide) hr (by simp [hne.symm,hj])
    (by simp [hne,Orders.advance]) y

end Input
end
end Shannon.Axial.Chains
