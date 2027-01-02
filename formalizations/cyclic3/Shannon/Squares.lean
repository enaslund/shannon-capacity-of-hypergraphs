module

public import Shannon.Trees
public import Mathlib.Tactic.FieldSimp

/-!
# Three squares on the arm alphabets

The weights are arbitrary nonnegative reals. Only the positions of
the cells enter the finite checks.
-/

@[expose] public section
namespace Shannon

instance decArms (k) (x y z : Fin (k+1)) : Decidable (Ak k x y z) := by
  unfold Ak
  infer_instance

namespace Square
open Shannon.Tree

def read (k l : ℕ) (x y z : Fin (k+1) × Fin (l+1)) : Bool :=
  decide (Ak k x.1 y.1 z.1 ∧ Ak l x.2 y.2 z.2)

def arm (a b c : Fin 4) : Tree (Fin 4 × Fin 4) :=
  triple (pair (leaf (0,a)) (leaf (b,0))) (leaf (b,c)) (leaf (c,b)) (leaf (a,a))

def three : Tree (Fin 4 × Fin 4) :=
  triple (leaf (0,0)) (arm 1 2 3) (arm 2 3 1) (arm 3 1 2)

def marker : Tree (Fin 3 × Fin 2) :=
  signed (leaf (0,0))
    (binary (pair (leaf (0,1)) (leaf (1,0))) (leaf (2,1)))
    (binary (leaf (2,0)) (leaf (1,1)))

def signs : Tree (Fin 3 × Fin 3) :=
  signed (leaf (0,0))
    (signed (pair (leaf (0,2)) (leaf (2,0))) (leaf (2,1)) (leaf (1,2)))
    (binary (pair (leaf (0,1)) (leaf (1,0))) (leaf (2,2)))

set_option maxHeartbeats 2000000 in
theorem three_ok : three.check (read 3 3) = true := by decide +kernel
theorem marker_ok : marker.check (read 2 1) = true := by decide +kernel
theorem signs_ok : signs.check (read 2 2) = true := by decide +kernel

end Square
namespace Valuation
open Shannon.Tree

variable (V : Valuation)

lemma three_square {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    V.three (a^2) (V.three (2*a*b) (b^2)) ≤ V.three a b ^ 2 := by
  have h : ∀ i, 0 ≤ ![a,b,b,b] i := by intro i; fin_cases i <;> assumption
  have e := in_product V (arms 3) (arms 3) h h _ Square.three_ok
    (fun _ _ _ r => decide_eq_true r)
  simp [Square.three, Square.arm, value_triple, value_pair, value,
    show a * b + b * a = 2*a*b by ring] at e
  rw [sq, sq, sq]
  exact e

lemma marker {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    V.A a (V.B (1+a*s) s) (V.B 1 s) ≤ V.F a 1 * V.B 1 s := by
  have h : ∀ i, 0 ≤ ![a, (1:ℝ), 1] i := by intro i; fin_cases i <;> simp [ha]
  have g : ∀ i, 0 ≤ ![(1:ℝ), s] i := by intro i; fin_cases i <;> simp [hs]
  have e := in_product V (arms 2) (arms 1) h g _ Square.marker_ok
    (fun _ _ _ r => decide_eq_true r)
  simpa [Square.marker, value_signed, value_binary, value_pair, value, add_comm, F, A, B] using e

lemma signs_square :
    V.A 1 (V.F 2 1) (V.B 2 1) ≤ V.F 1 1 ^ 2 := by
  have h : ∀ i, 0 ≤ ![(1:ℝ),1,1] i := by intro i; fin_cases i <;> norm_num
  have e := in_product V (arms 2) (arms 2) h h _ Square.signs_ok
    (fun _ _ _ r => decide_eq_true r)
  norm_num [Square.signs, value_signed, value_binary, value_pair, value] at e
  rw [sq]
  exact e

end Valuation
end Shannon
