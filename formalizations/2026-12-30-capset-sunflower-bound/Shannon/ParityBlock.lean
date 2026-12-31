module

public import Shannon.ParityClaim

@[expose] public section

/-!
# The limiting ordered comparison

Dividing by the cost of the next block replaces the two eigenvalues
in the limit by 1 and q². Keeping both outputs is essential because a
later position may use either parity class.
-/

noncomputable section
namespace Shannon.Parity
open Tensor Filter
open scoped Topology

variable {T : Graph} (V : Global T)

def nextX (q c a b : ℝ) := (1+q^2)/2*a + (1-q^2)/2*(b+c*width V)
def nextY (q c a b : ℝ) :=
  (1-q^2)/2*a + (1+q^2)/2*b + (1-q)^2/2*(c*width V)

variable {V} {B : Block} {D : Board} {J : Mask} {w l : ℕ} {a b : ℝ}

theorem Claim.block (X : Claim V D w B J 1 l a) (Y : Claim V D w B J 2 l b) :
    Claim V D w B J 1 (l+1) (nextX V B.q (B.q^l) a b) ∧
    Claim V D w B J 2 (l+1) (nextY V B.q (B.q^l) a b) := by
  obtain ⟨f,hf,F⟩ := X.limit
  obtain ⟨g,hg,G⟩ := Y.limit
  let t := fun n => (1+B.step n)^n
  let u := fun n => (1-B.step n)^n
  let x := fun n => flowX V (t n) (u n) (f n) (g n)
  let y := fun n => flowY V (t n) (u n) (f n) (g n)
  have h : ∀ᶠ n in atTop,
      Price V (pad w D (B.ratio V n)) (span w J ((l+1)*n)) 1 (x n) ∧
      Price V (pad w D (B.ratio V n)) (span w J ((l+1)*n)) 2 (y n) := by
    filter_upwards [F,G,eventually_gt_atTop 0] with n hn hm hp
    rw [Nat.succ_mul]
    exact iterate X.small (B.step_pos hp) hn hm n
  have hs := ((B.plus.add B.minus).div_const 2)
  have hd := ((B.plus.sub B.minus).div_const 2)
  have ha := X.pos
  have hb := Y.pos
  have ho := width_pos V
  have hp := B.pos
  have hl : 0 < 1-B.q^2 := sub_pos.mpr (pow_lt_one₀ hp.le B.lt (by decide))
  constructor
  · refine ⟨X.small,by unfold nextX; positivity,by simp,x,?_,h.mono fun _ hn => hn.1⟩
    convert (hs.mul hf).add (hd.mul (hg.add_const (width V))) using 2 <;> try rfl
    unfold nextX
    rw [pow_succ]
    field_simp
    ring
  · refine ⟨X.small,by unfold nextY; positivity,by simp,y,?_,h.mono fun _ hn => hn.2⟩
    convert ((hd.mul hf).add (hs.mul hg)).add ((hs.sub_const 1).mul_const (width V)) using 2 <;> try rfl
    unfold nextY
    rw [pow_succ]
    field_simp
    ring

/-- Consecutive blocks multiply the discounts. This allows different
orders of the finite pivots at a common total number of blocks. -/
theorem Claim.blocks (X : Claim V D w B J 1 l a) (Y : Claim V D w B J 2 l b) (n : ℕ) :
    Claim V D w B J 1 (l+n) (nextX V (B.q^n) (B.q^l) a b) ∧
    Claim V D w B J 2 (l+n) (nextY V (B.q^n) (B.q^l) a b) := by
  induction n with
  | zero =>
    rw [pow_zero, show nextX V 1 (B.q^l) a b = a by unfold nextX; ring,
      show nextY V 1 (B.q^l) a b = b by unfold nextY; ring]
    exact ⟨X,Y⟩
  | succ n ih =>
    convert ih.1.block ih.2 using 2 <;>
      simp only [nextX,nextY,pow_succ,pow_add] <;> ring

end Shannon.Parity
