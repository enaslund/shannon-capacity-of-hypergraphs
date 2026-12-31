module

public import Shannon.ParityHole

@[expose] public section

/-!
# A block with one word removed

Only the path that stays absent throughout a block sees the missing
word. Before normalization the difference from the ordinary lower
estimate is therefore constant. This holds for either parity.
-/

noncomputable section
namespace Shannon.Parity.Hole
open Tensor Target Filter
open scoped Topology

variable {T : Graph} {V : Global T} {D : Board} {J L : Mask} {w k l : ℕ}
  {B : Block} {x y d h : ℝ}

def side (s : Bool) : Digit := if s then 2 else 1

def partialFlow (V : Global T) (s : Bool) (t u x y d : ℝ) :=
  if s then d-y + flowY V t u x y else d-x + flowX V t u x y

private theorem finite (s : Bool) (hw : ∀ i ∈ J, i < w) (hl : L ⊆ J) (hh : 0 < h)
    (X : Price V (pad w D (h*width V)) (span w J k) 1 x)
    (Y : Price V (pad w D (h*width V)) (span w J k) 2 y)
    (Z : Deleted V (pad w D (h*width V)) (span w J k) L (side s) d) (n : ℕ) :
    Deleted V (pad w D (h*width V)) (span w J (k+n)) L (side s)
      (partialFlow V s ((1+h)^n) ((1-h)^n) x y d) := by
  have hu := width_pos V
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,show partialFlow V s 1 1 x y d = d by
      unfold partialFlow flowX flowY; split <;> ring]
    exact Z
  | succ n ih =>
    obtain ⟨A,B⟩ := iterate hw hh X Y n
    have j := span_fresh hw (k+n)
    have hn : w+(k+n) ∉ L := fun e => j (Finset.mem_union.mpr (Or.inl (hl e)))
    have e : (pad w D (h*width V) (w+(k+n))).total = h*width V := by
      simp [pad,Site.total,mul_pos hh hu]
    have cancel (z : ℝ) : h*width V*z / width V = h*z := by field_simp
    rw [Nat.add_succ,span_succ,pow_succ',pow_succ']
    have hd := ih.pos
    cases s
    · have a := delete_odd j hn ih B
      rw [e] at a
      simp only [partialFlow,ite_false,Bool.false_eq_true,stepX,← add_assoc] at *
      have hb := B.pos
      refine reduce a (by positivity) ?_
      have t := slope_lower V (mul_nonneg (mul_pos hh hu).le hb.le)
        (add_nonneg hd.le (mul_pos hh hu).le)
      rwa [cancel] at t
    · have a := delete_even j hn A ih
      rw [e] at a
      simp only [partialFlow,ite_true,stepY,← add_assoc] at *
      have ha := A.pos
      refine reduce a (by positivity) ?_
      have t := slope_lower V (mul_nonneg (mul_pos hh hu).le ha.le) hd.le
      rwa [cancel] at t

def next (V : Global T) (q : ℝ) (s : Bool) (c x y d : ℝ) :=
  let stay := (1-q)^2/2
  let cross := (1-q^2)/2
  let u := y+c*width V
  q*d + if s then cross*x+stay*u else stay*x+cross*u

theorem block (s : Bool) (X : Claim V D w B J 1 l x) (Y : Claim V D w B J 2 l y)
    (Z : Hole V D w B J L (side s) l d) :
    Hole V D w B J L (side s) (l+1) (next V B.q s (B.q^l) x y d) := by
  obtain ⟨f,hf,F⟩ := X.limit
  obtain ⟨g,hg,G⟩ := Y.limit
  obtain ⟨r,hr,R⟩ := Z.limit
  let z n := partialFlow V s ((1+B.step n)^n) ((1-B.step n)^n) (f n) (g n) (r n)
  have hp := B.pos
  have ho := width_pos V
  have ha := X.pos
  have hb := Y.pos
  have hd := Z.pos
  have hl : 0 < 1-B.q^2 := sub_pos.mpr (pow_lt_one₀ hp.le B.lt (by decide))
  refine ⟨Z.marked,Z.size,by unfold next; dsimp only; split <;> positivity,z,?_,?_⟩
  · have u := ((B.plus.add B.minus).div_const 2)
    have v := ((B.plus.sub B.minus).div_const 2)
    unfold z partialFlow next
    cases s
    · convert (hr.sub hf).add ((u.mul hf).add (v.mul (hg.add_const (width V)))) using 2 <;> try rfl
      dsimp
      rw [pow_succ]
      field_simp
      ring
    · convert (hr.sub hg).add (((v.mul hf).add (u.mul hg)).add
        ((u.sub_const 1).mul_const (width V))) using 2 <;> try rfl
      dsimp
      rw [pow_succ]
      field_simp
      ring
  filter_upwards [F,G,R,eventually_gt_atTop 0] with n a b c hn
  rw [Nat.succ_mul]
  exact finite s X.small Z.marked.inc (B.step_pos hn) a b c n

theorem blocks (s : Bool) (X : Claim V D w B J 1 l x) (Y : Claim V D w B J 2 l y)
    (Z : Hole V D w B J L (side s) l d) (n : ℕ) :
    Hole V D w B J L (side s) (l+n) (next V (B.q^n) s (B.q^l) x y d) := by
  induction n with
  | zero =>
    rw [pow_zero,show next V 1 s (B.q^l) x y d = d by unfold next; split <;> ring]
    exact Z
  | succ n ih =>
    obtain ⟨u,v⟩ := X.blocks Y n
    convert block s u v ih using 1
    cases s <;> simp only [next,nextX,nextY,pow_succ,pow_add,ite_true,ite_false,
      Bool.false_eq_true] <;> ring

end Shannon.Parity.Hole
