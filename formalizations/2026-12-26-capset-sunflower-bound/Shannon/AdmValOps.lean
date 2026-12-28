module

public import Shannon.AdmValPoint
public import Shannon.AdmPlan

@[expose] public section

/-!
# Arithmetic interface for the signed products

The model permits unpriced letters of weight zero. The arithmetic may
represent them with a sentinel. Operations indexed by a natural number
can use any verified supporting form selected by the index.
-/

namespace Shannon.AdmVal
open Tensor Adm Adm.Partition

structure Ops (α : Type) extends Prices α where
  zero : α
  one : α
  six : α
  ten : α
  sixth : α
  mul : α → α → α

variable {Ω : Graph} {α : Type}

structure Sound (V : Global Ω) (F : Ops α) (L : α → ℝ → Prop) : Prop where
  nonneg {a x} : L a x → 0 ≤ x
  zero : L F.zero 0
  one : L F.one 1
  six : L F.six 6
  ten : L F.ten 10
  sixth : L F.sixth (1 / 6)
  plus {a b x y} : L a x → L b y → L (F.plus a b) (x+y)
  mul {a b x y} : L a x → L b y → L (F.mul a b) (x*y)
  sun {a b x y} (j : ℕ) : L a x → L b y → L (F.sun j a b) (S V x y)
  tri {a b c x y z} (j : ℕ) : L a x → L b y → L c z → L (F.tri j a b c) (A V x y z)
  quad {a b c d x y z t} (j : ℕ) :
    L a x → L b y → L c z → L d t → L (F.quad j a b c d) (K V x y z t)

namespace Sound
variable {V : Global Ω} {F : Ops α} {L : α → ℝ → Prop}

lemma tree (h : Sound V F L) {w : ℕ → α} {u : ℕ → ℝ}
    (hw : ∀ i, L (w i) (u i)) (t : Tree) :
    L (t.run F.toPrices w) (t.run (exactPrices V) u) := by
  induction t with
  | leaf i => exact hw i
  | pair s i _ _ a b =>
    cases s
    · exact h.plus a b
    · exact h.sun i a b
  | tri i _ _ _ a b c => exact h.tri i a b c
  | quad i _ _ _ _ a b c d => exact h.quad i a b c d

end Sound
end Shannon.AdmVal
