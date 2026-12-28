module

public import Shannon.ParityLimit

@[expose] public section

/-!
# Iterating one ordered position

Writing h for the doubled weight divided by the reciprocal slope,
one step has linear part with diagonal 1 and off-diagonal h. Its
eigenvalues are 1+h and 1-h. Only the odd price receives a copy
of the new present letter.
-/

noncomputable section
namespace Shannon.Parity
open Tensor Target Region

variable {T : Graph} (V : Global T)

def flowX (t u x y : ℝ) := (t+u)/2*x + (t-u)/2*(y + width V)
def flowY (t u x y : ℝ) := (t-u)/2*x + (t+u)/2*y + ((t+u)/2-1)*width V

private lemma stepX (t u x y h : ℝ) :
    flowX V ((1+h)*t) ((1-h)*u) x y =
    flowX V t u x y + h*width V + h*flowY V t u x y := by
  unfold flowX flowY
  ring

private lemma stepY (t u x y h : ℝ) :
    flowY V ((1+h)*t) ((1-h)*u) x y = flowY V t u x y + h*flowX V t u x y := by
  unfold flowX flowY
  ring

variable {V} {D : Board} {J : Mask} {w k : ℕ} {x y h : ℝ}

theorem iterate (hw : ∀ i ∈ J, i < w) (hh : 0 < h)
    (X : Price V (pad w D (h*width V)) (span w J k) 1 x)
    (Y : Price V (pad w D (h*width V)) (span w J k) 2 y) (n : ℕ) :
    Price V (pad w D (h*width V)) (span w J (k+n)) 1
      (flowX V ((1+h)^n) ((1-h)^n) x y) ∧
    Price V (pad w D (h*width V)) (span w J (k+n)) 2
      (flowY V ((1+h)^n) ((1-h)^n) x y) := by
  have hu := width_pos V
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,show flowX V 1 1 x y = x by unfold flowX; ring,
      show flowY V 1 1 x y = y by unfold flowY; ring]
    exact ⟨X,Y⟩
  | succ n ih =>
    let a := flowX V ((1+h)^n) ((1-h)^n) x y
    let b := flowY V ((1+h)^n) ((1-h)^n) x y
    have ha : 0 < a := ih.1.pos
    have hb : 0 < b := ih.2.pos
    have j := span_fresh hw (k+n)
    have hX := odd_step j ih.1 ih.2
    have hY := even_step j ih.1 ih.2
    have e : (pad w D (h*width V) (w+(k+n))).total = h*width V := by
      simp [pad,Site.total,mul_pos hh hu]
    rw [e] at hX hY
    rw [Nat.add_succ,span_succ,pow_succ',pow_succ',stepX,stepY]
    have cancel (z : ℝ) : h*width V*z / width V = h*z := by field_simp
    constructor
    · apply down hX (show 0 < a+h*width V+h*b by positivity)
      have t := slope_lower V (show 0 ≤ h*width V*b by positivity)
        (show 0 ≤ a+h*width V by positivity)
      rwa [cancel] at t
    · apply down hY (show 0 < b+h*a by positivity)
      have t := slope_lower V (show 0 ≤ h*width V*a by positivity) hb.le
      rwa [cancel] at t

end Shannon.Parity
