module

public import Shannon.Gates
public import Shannon.Alternative

@[expose] public section

/-!
# Pricing the four alternative splittings

Each ordered gate consumes the numerator of a frequency. Each independent
sum consumes the numerator of its first child's share. The two-position
tables use the postorder traversal of the two displayed trees, with the
ordinary output swap performed only after both prices are determined.
-/

namespace Shannon.Ledger
open Tensor (Global Graph)

def choice (z : Array ℕ) (i : ℕ) := z[i]?.getD 0
def mixAt (z : Array ℕ) (i : ℕ) := mixture (min (choice z i) (10^12))
def gateAt (z : Array ℕ) (i : ℕ) := gate (choice z i)

/-- For the one-position tables the two outer gates share a computation
of the inputs x and y. Entry 3 prices the common sum in the second gate.
For two positions k,j the low bit represents j. -/
def extra (a e d t u : Expr) (two mark side : Bool) (z : Array ℕ) : Expr :=
  let m := mixAt z
  let s := gateAt z
  if two then
    let at' := add a t
    let au := add a u
    let atu := add at' u
    let et := add e t
    let etu := add et u
    let eu := add e u
    let dt := add d t
    let dtu := add dt u
    let du := add d u
    if mark then
      if side then
        s 12 (s 8 (m 6 eu dtu) (m 7 atu du)) (m 11 au (s 10 (s 9 et dt) d))
      else
        s 5 (s 1 (s 0 etu dtu) dt) (m 4 at' (s 3 (m 2 e du) d))
    else
      if side then
        s 5 (s 2 (m 0 eu dtu) (m 1 atu du)) (s 4 (s 3 et dt) d)
      else
        s 12 (s 7 (s 6 etu dtu) dt) (m 11 at' (s 10 (m 8 e du) (m 9 au d)))
  else
    let x := m 0 e (add t d)
    let y := add t (s 1 e d)
    let b := m 3 (add t a) d
    if mark then
      if side then s 4 y b else s 2 x d
    else
      if side then s 2 y d else s 4 x b

variable {B : Graph} {V : Global B} {h x : ℝ → ℝ} {φ : ℕ → ℝ}
  {a' e' d' t u : Expr} {a e d : ℝ}

/-- Every choice gives a price on the same physical arm as the ordinary
or marked construction. The other arm may be priced independently. -/
theorem extra_est (G : Good V h x φ) {v : ℕ → ℝ} (hv : ∀ j, 0 < v j)
    (A : Est φ a' a) (E : Est φ e' e) (D : Est φ d' d) (k j : ℕ)
    (T : Est φ t (v k)) (U : Est φ u (v j)) (two mark side : Bool)
    (z : Array ℕ) (hne : two = true → k ≠ j) :
    ∃ r, (Schedule.marked a e d).Arm v V (if two then {k,j} else {k})
      (if mark then some (if two then j else k) else none) (if side then 2 else 1) r ∧
      Est φ (extra a' e' d' t u two mark side z) r := by
  have m (i : ℕ) {x y : Expr} {a b : ℝ} (P : Est φ x a) (Q : Est φ y b) :
      Est φ (mixAt z i x y) (a+b) := Est.mix G.zero (choice z i) P Q
  have s (i : ℕ) {u w : Expr} {a b : ℝ} (P : Est φ u a) (Q : Est φ w b) :
      Est φ (gateAt z i u w) (Binary.S V a b) := Est.gate G (choice z i) P Q
  cases two
  · have X := m 0 E (T.mul D)
    have Y := T.mul (s 1 E D)
    have R := m 3 (T.mul A) D
    cases mark
    · obtain ⟨P,Q⟩ := Schedule.altJ V v hv A.1 E.1 D.1 k
      cases side
      · exact ⟨_,P,s 4 X R⟩
      · exact ⟨_,Q,s 2 Y D⟩
    · obtain ⟨P,Q⟩ := Schedule.altI V v hv A.1 E.1 D.1 k
      cases side
      · exact ⟨_,P,s 2 X D⟩
      · exact ⟨_,Q,s 4 Y R⟩
  · have at' := A.mul T
    have au := A.mul U
    have atu := at'.mul U
    have et := E.mul T
    have etu := et.mul U
    have eu := E.mul U
    have dt := D.mul T
    have dtu := dt.mul U
    have du := D.mul U
    cases mark
    · obtain ⟨P,Q⟩ := Schedule.altW0 V v hv A.1 E.1 D.1 k j (hne rfl)
      cases side
      · exact ⟨_,P,s 12 (s 7 (s 6 etu dtu) dt) (m 11 at' (s 10 (m 8 E du) (m 9 au D)))⟩
      · exact ⟨_,Q,s 5 (s 2 (m 0 eu dtu) (m 1 atu du)) (s 4 (s 3 et dt) D)⟩
    · obtain ⟨P,Q⟩ := Schedule.altW1 V v hv A.1 E.1 D.1 k j (hne rfl)
      cases side
      · exact ⟨_,P,s 5 (s 1 (s 0 etu dtu) dt) (m 4 at' (s 3 (m 2 E du) D))⟩
      · exact ⟨_,Q,s 12 (s 8 (m 6 eu dtu) (m 7 atu du)) (m 11 au (s 10 (s 9 et dt) D))⟩

end Shannon.Ledger
