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

/-- A jump with code k traverses k+1 blocks. -/
def Table.num (k : ℕ) := D.u^(k+1)
def Table.den (k : ℕ) := D.v^(k+1)

lemma Table.boundsN (k : ℕ) : 0 < D.num k ∧ D.num k < D.den k :=
  ⟨pow_pos D.bounds.1 _,Nat.pow_lt_pow_left D.bounds.2 (Nat.succ_ne_zero k)⟩

lemma Table.ratio_eq (k : ℕ) : D.block.q^(k+1) = (D.num k : ℝ)/D.den k := by
  simp only [block,num,den,div_pow,Nat.cast_pow]

def Table.stay (k : ℕ) := Price.fixed ((D.den k)^2+(D.num k)^2) (2*(D.den k)^2)
def Table.cross (k : ℕ) := Price.fixed ((D.den k)^2-(D.num k)^2) (2*(D.den k)^2)
def Table.extra (k : ℕ) := Price.fixed (((D.den k)-(D.num k))^2) (2*(D.den k)^2)

lemma stay_ok (k : ℕ) : M.Valid b (D.stay k) ((1+(D.block.q^(k+1))^2)/2) := by
  have h := (D.boundsN k).1.trans (D.boundsN k).2
  have e := M.fixed b (by positivity : 0 < (D.den k)^2+(D.num k)^2) (by positivity : 0 < 2*(D.den k)^2)
  apply e.mono
  apply le_of_eq
  push_cast
  rw [D.ratio_eq]
  field_simp

lemma cross_ok (k : ℕ) : M.Valid b (D.cross k) ((1-(D.block.q^(k+1))^2)/2) := by
  have h := (D.boundsN k).1.trans (D.boundsN k).2
  have g := Nat.pow_lt_pow_left (D.boundsN k).2 (by decide : 2 ≠ 0)
  have e := M.fixed b (Nat.sub_pos_of_lt g) (by positivity : 0 < 2*(D.den k)^2)
  apply e.mono
  apply le_of_eq
  rw [Nat.cast_sub g.le]
  push_cast
  rw [D.ratio_eq]
  field_simp

lemma extra_ok (k : ℕ) : M.Valid b (D.extra k) ((1-(D.block.q^(k+1)))^2/2) := by
  have h := (D.boundsN k).1.trans (D.boundsN k).2
  have e := M.fixed b (pow_pos (Nat.sub_pos_of_lt (D.boundsN k).2) 2) (by positivity : 0 < 2*(D.den k)^2)
  apply e.mono
  apply le_of_eq
  rw [Nat.cast_pow,Nat.cast_sub (D.boundsN k).2.le]
  push_cast
  rw [D.ratio_eq]
  field_simp

def moveX (k n : ℕ) (a c : Price) :=
  D.stay k * a + D.cross k * (c+D.price^n*Price.direct (ref b) 5)

def moveY (k n : ℕ) (a c : Price) :=
  D.cross k * a + D.stay k * c + D.extra k * (D.price^n*Price.direct (ref b) 5)

variable {a c : Price} {x y : ℝ}

lemma moveX_ok (k n : ℕ) (hx : M.Valid b a x) (hy : M.Valid b c y) :
    M.Valid b (moveX b D k n a c) (Parity.nextX M.V (D.block.q^(k+1)) (D.block.q^n) x y) :=
  ((stay_ok b M D k).mul hx).add
    ((cross_ok b M D k).mul (hy.add ((center_ok b M D n).mul (M.width b))))

lemma moveY_ok (k n : ℕ) (hx : M.Valid b a x) (hy : M.Valid b c y) :
    M.Valid b (moveY b D k n a c) (Parity.nextY M.V (D.block.q^(k+1)) (D.block.q^n) x y) :=
  (((cross_ok b M D k).mul hx).add ((stay_ok b M D k).mul hy)).add
    ((extra_ok b M D k).mul ((center_ok b M D n).mul (M.width b)))

def settle (m n : ℕ) (a c : Price) :=
  (Price.direct (ref b) 1 * D.price^n + half (a+c)) * discount b D m 63

lemma settle_ok {m n : ℕ} (hx : M.Valid b a x) (hy : M.Valid b c y)
    (X : Parity.Claim M.V (board M D) 63 D.block (sites m) 1 n x)
    (Y : Parity.Claim M.V (board M D) 63 D.block (sites m) 2 n y) :
    M.Valid b (settle b D m n a c) 1 := by
  have h := (Wave.equalArms (W := M.V) (d := rate M.V) (rate_line M.V)).2
    (pow_pos D.block.pos n) X.pos Y.pos
  have s := ((M.coeff b).mul (center_ok b M D n)).add (half_ok b M (hx.add hy))
  have e := s.mono (show rate M.V * D.block.q^n + (x+y)/2 ≤
    Parity.bill M.V (board M D) (sites m) from
      le_trans (by linarith only [h]) (X.close Y))
  exact (e.mul (discount_ok b M D m 63)).mono (mul_inv_cancel₀ e.pos.ne').le

end Shannon.Axial.Masks
