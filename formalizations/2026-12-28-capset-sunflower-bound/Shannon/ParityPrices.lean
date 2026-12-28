module

public import Shannon.ParityTable
public import Shannon.WaveOrders

@[expose] public section

/-!
# Block transfers and the signed closing inequality

For a block of discount q, the coefficients are (1+q²)/2, (1−q²)/2
and (1−q)²/2. They are computed as positive rational numbers before
rounding. The signed bound uses the mean of the two final arms.
-/

namespace Shannon.Axial.Masks
open Tensor Target Tangent

variable (b : Book) (M : Market) (D : Table)

def Table.stay := Price.fixed (D.v^2+D.u^2) (2*D.v^2)
def Table.cross := Price.fixed (D.v^2-D.u^2) (2*D.v^2)
def Table.extra := Price.fixed ((D.v-D.u)^2) (2*D.v^2)

lemma stay_ok : M.Valid b D.stay ((1+D.block.q^2)/2) := by
  have h := D.bounds.1.trans D.bounds.2
  have e := M.fixed b (by positivity : 0 < D.v^2+D.u^2) (by positivity : 0 < 2*D.v^2)
  apply e.mono
  apply le_of_eq
  push_cast
  unfold Table.block
  dsimp
  field_simp

lemma cross_ok : M.Valid b D.cross ((1-D.block.q^2)/2) := by
  have h := D.bounds.1.trans D.bounds.2
  have g := Nat.pow_lt_pow_left D.bounds.2 (by decide : 2 ≠ 0)
  have e := M.fixed b (Nat.sub_pos_of_lt g) (by positivity : 0 < 2*D.v^2)
  apply e.mono
  apply le_of_eq
  rw [Nat.cast_sub g.le]
  push_cast
  unfold Table.block
  dsimp
  field_simp

lemma extra_ok : M.Valid b D.extra ((1-D.block.q)^2/2) := by
  have h := D.bounds.1.trans D.bounds.2
  have e := M.fixed b (pow_pos (Nat.sub_pos_of_lt D.bounds.2) 2) (by positivity : 0 < 2*D.v^2)
  apply e.mono
  apply le_of_eq
  rw [Nat.cast_pow,Nat.cast_sub D.bounds.2.le]
  push_cast
  unfold Table.block
  dsimp
  field_simp

def moveX (n : ℕ) (a c : Price) :=
  D.stay*a + D.cross*(c+D.price^n*Price.direct (ref b) 5)

def moveY (n : ℕ) (a c : Price) :=
  D.cross*a + D.stay*c + D.extra*(D.price^n*Price.direct (ref b) 5)

variable {a c : Price} {x y : ℝ}

lemma moveX_ok (n : ℕ) (hx : M.Valid b a x) (hy : M.Valid b c y) :
    M.Valid b (moveX b D n a c) (Parity.nextX M.V D.block (D.block.q^n) x y) :=
  ((stay_ok b M D).mul hx).add
    ((cross_ok b M D).mul (hy.add ((center_ok b M D n).mul (M.width b))))

lemma moveY_ok (n : ℕ) (hx : M.Valid b a x) (hy : M.Valid b c y) :
    M.Valid b (moveY b D n a c) (Parity.nextY M.V D.block (D.block.q^n) x y) :=
  (((cross_ok b M D).mul hx).add ((stay_ok b M D).mul hy)).add
    ((extra_ok b M D).mul ((center_ok b M D n).mul (M.width b)))

def settle (m n : ℕ) (a c : Price) :=
  (Price.direct (ref b) 1 * D.price^n + half (a+c)) * discount b D m 32

lemma settle_ok {m n : ℕ} (hx : M.Valid b a x) (hy : M.Valid b c y)
    (X : Parity.Claim M.V (board M D) 32 D.block (sites m) 1 n x)
    (Y : Parity.Claim M.V (board M D) 32 D.block (sites m) 2 n y) :
    M.Valid b (settle b D m n a c) 1 := by
  have h := (Wave.equalArms (W := M.V) (d := rate M.V) (rate_line M.V)).2
    (pow_pos D.block.pos n) X.pos Y.pos
  have s := ((M.coeff b).mul (center_ok b M D n)).add (half_ok b M (hx.add hy))
  have e := s.mono (show rate M.V * D.block.q^n + (x+y)/2 ≤
    Parity.bill M.V (board M D) (sites m) from
      le_trans (by linarith only [h]) (X.close Y))
  exact (e.mul (discount_ok b M D m 32)).mono (mul_inv_cancel₀ e.pos.ne').le

end Shannon.Axial.Masks
