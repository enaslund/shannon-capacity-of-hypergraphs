module

public import Shannon.Profiles
public import Mathlib.Tactic.LinearCombination

/-!
# Laurent expansions of the marked-tree inequalities

At a finite contact the form may change at every fork. For the
derivative comparison we use a matching form at every fork and
separate off the constant 1. Both cases use the same expansion.
-/

@[expose] public section
namespace Shannon.Certificate
open Laurent Marker

abbrev Indices := ℕ → ℕ
abbrev Choices := ℕ → ℕ → ℕ

/-- Position i uses contact u(i). The form selector also sees the
heap index j of the current node. -/
def matching (u : Indices) : Choices := fun i _ => u i + 1

def zeros (u : Indices) : List ℕ → Term
  | [] => 1
  | i::s => d false (u i) * zeros u s

def tags : ℕ → Term
  | 0 => 1
  | n+1 => tags n * .var 4

def mark (a : Poly) : Option ℕ → Poly
  | none => 0
  | some k => tags k • a

def centerTerm (u : Indices) (T : Plan) := zeros u T.positions * tags 2

def branch (c : Samples) (u : Indices) (f : Choices) (a b : Poly) : Plan → ℕ → Poly
  | .tip, _ => b
  | .fork i m l r, j =>
    dot (form c false (f i j))
      (d false (u i) • branch c u f a b l (2*j+1) +
        (e false (u i) * zeros u l.positions) • mark a (cost m))
      (e false (u i) • branch c u f a b r (2*j+2))

def finite (c : Samples) (T : Plan) (u : Indices) (f : Choices) (input outer : ℕ) :=
  let a := Poly.single (d true input)
  let b := Poly.single (e true input)
  dot (form c true outer) (centerTerm u T • a) (branch c u f a b T 0)

def derivative (c : Samples) (T : Plan) (u : Indices) : Poly :=
  Poly.single (centerTerm u T) + (Term.inv 3) • branch c u (matching u) 1 0 T 0

noncomputable section
variable (c : Samples) (V : Valuation) (u : Indices)
local notation "X" => point c V

def inputs : Marker.Inputs := fun i => ((d false (u i)).eval X, (e false (u i)).eval X)

lemma inputs_valid : Valid V (inputs c V u) := fun _ =>
  ⟨Term.nonneg (point_pos c V) _,Term.nonneg (point_pos c V) _, (contact c V false _).unit.le⟩

lemma eval_zeros (s : List ℕ) : (zeros u s).eval X = mass (inputs c V u) s 0 := by
  induction s with
  | nil => simp [zeros]
  | cons i s h => simp [zeros, h, mass_cons, factor, inputs]

lemma eval_tags (n : ℕ) : (tags n).eval X = r V ^ n := by
  induction n with
  | zero => simp [tags]
  | succ n ih => rw [tags,Term.eval_mul, ih, pow_succ]; rfl

lemma eval_mark (a : Poly) (k : Option ℕ) :
    (mark a k).eval X = value (r V) k * a.eval X := by
  cases k <;> simp [mark,value,eval_tags]

/-- Keeping a constant v in the unmarked leaves is possible when the
selected forms touch at the input weights, since h d + g e = 1. -/
lemma branch_bound (f : Choices) (a b : Poly) (T : Plan) (j : ℕ) {v z : ℝ}
    (hz : 0 ≤ z) (nv : 0 ≤ v) (hv : v = 0 ∨ f = matching u) :
    v + z * (branch c u f a b T j).eval X ≤
    T.price V (inputs c V u) (z * a.eval X) (v + z * b.eval X) := by
  induction T generalizing j with
  | tip => exact le_rfl
  | fork i m l R L H =>
    let w := inputs c V u
    let A := form c false (f i j)
    let D := mass w l.positions 0
    let E := value (r V) (cost m)
    let y := (branch c u f a b l (2*j+1)).eval X
    let y' := (branch c u f a b R (2*j+2)).eval X
    have hw := inputs_valid c V u i
    have hd : 0 ≤ (w i).1 := hw.1
    have he : 0 ≤ (w i).2 := hw.2.1
    have e0 : v = v * (A.1.eval X * (w i).1 + A.2.eval X * (w i).2) := by
      rcases hv with h|rfl
      · rw [h,zero_mul]
      · change _ = v * ((form c false (u i+1)).1.eval X * (d false (u i)).eval X +
          (form c false (u i+1)).2.eval X * (e false (u i)).eval X)
        rw [matched,mul_one]
    rw [Plan.price]
    refine le_trans ?_ (V.B_gauge.mono
      (add_le_add (mul_le_mul_of_nonneg_left (L (2*j+1)) hd) le_rfl)
      (mul_le_mul_of_nonneg_left (H (2*j+2)) he))
    have ef : 0 ≤ E := by
      unfold E; cases cost m with
      | none => exact le_rfl
      | some k => exact pow_nonneg (r_pos V).le k
    have nn := point_pos c V
    have nx := a.nonneg nn
    have h₁ : 0 ≤ (w i).1 * (v + z*y) + (w i).2 * (z * a.eval X * D * E) := by
      have ny : 0 ≤ y := Poly.nonneg nn _
      have nd : 0 ≤ D := mass_nonneg (inputs_valid c V u) _ _
      positivity
    have h₂ : 0 ≤ (w i).2 * (v + z*y') := by
      have ny : 0 ≤ y' := Poly.nonneg nn _
      positivity
    refine le_trans ?_ ((support c V false (f i j)).bound h₁ h₂)
    simp only [branch,dot,Poly.eval_add,Poly.eval_scale,Term.eval_mul,eval_zeros,eval_mark]
    change v + z * (A.1.eval X * ((w i).1*y+(w i).2*D*(E*a.eval X)) +
      A.2.eval X * ((w i).2*y')) ≤
      A.1.eval X * ((w i).1*(v+z*y)+(w i).2*(z*a.eval X*D*E)) +
      A.2.eval X * ((w i).2*(v+z*y'))
    exact le_of_eq (by linear_combination e0)

theorem finite_bound {T : Plan} (ht : T.ok) (f : Choices) (input outer : ℕ) :
    (finite c T u f input outer).eval X ≤ 1 := by
  let a := Poly.single (d true input)
  let b := Poly.single (e true input)
  have h := branch_bound c V u f a b T 0 (v := 0) zero_le_one le_rfl (.inl rfl)
  simp only [one_mul, zero_add] at h
  refine (dot_bound c V true outer _ _).trans ?_
  have hl := Plan.inequality (inputs_valid c V u) (a.nonneg (point_pos c V))
    (b.nonneg (point_pos c V)) ht
  refine (V.F_gauge.mono ?_ h).trans (hl.trans_eq ?_)
  · simp only [centerTerm, Poly.eval_scale, Term.eval_mul, eval_zeros, eval_tags]
    exact le_of_eq (by ring)
  · simp only [a,b,Poly.eval_single]
    exact (contact c V true input).unit

theorem derivative_bound {T : Plan} (ht : T.ok) : (derivative c T u).eval X ≤ 1 := by
  let C := mass (inputs c V u) T.positions 0 * r V ^ 2
  let R := (branch c u (matching u) 1 0 T 0).eval X
  have h : V.sig*C+R ≤ V.sig := by
    apply V.sig_test
    intro a ha
    have eb := branch_bound c V u (matching u) 1 0 T 0 (v := 1) ha.le zero_le_one (.inr rfl)
    simp only [Poly.eval_one, Poly.eval_zero, mul_one, mul_zero, add_zero] at eb
    have hl := Plan.inequality (inputs_valid c V u) ha.le zero_le_one ht
    apply le_trans _ ((V.F_gauge.mono le_rfl eb).trans hl)
    have nn : 0 ≤ R := Poly.nonneg (point_pos c V) _
    have nc : 0 ≤ C := mul_nonneg (mass_nonneg (inputs_valid c V u) _ _) (sq_nonneg _)
    rw [mul_assoc]
    exact le_trans (le_of_eq (by unfold C; ring))
      (V.sig_support (mul_nonneg ha.le nc) (by positivity))
  simp only [derivative, Poly.eval_add, Poly.eval_single, Poly.eval_scale, centerTerm,
    Term.eval, eval_zeros, eval_tags]
  change C + V.sig⁻¹ * R ≤ 1
  apply (mul_le_mul_iff_right₀ V.sig_pos).mp
  rw [mul_add, ← mul_assoc V.sig V.sig⁻¹, mul_inv_cancel₀ V.sig_pos.ne', one_mul, mul_one]
  exact h

end
end Shannon.Certificate
