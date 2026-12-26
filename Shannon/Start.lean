module

public import Shannon.Program
public import Shannon.AltPrice
public import Shannon.SevenPrice

@[expose] public section

/-!
# Initializing the schedule checker

Each ordinary or marked seed supplies two valid arms on the empty set.
In a fresh reading of the six-coordinate seed, the centre gate may use
its own frequency. Its physical weight stays fixed.
-/

namespace Shannon.Ledger
open Tensor (Global Graph)
open Schedule

variable {T : Graph} {V : Global T} {h x : ℝ → ℝ} {φ : ℕ → ℝ}
  {a b c : ℝ} {a' b' c' : Expr}

private lemma singleton {α : Type} (V : Global T) (B : Base α)
    (v : ℕ → ℝ) (i : α) (hi : 0 < B.w i) :
    B.Arm v V ∅ none (B.role i) (B.w i) :=
  Region.point (x := (i,∅)) ⟨Finset.empty_subset _,rfl⟩ hi (by simp [Base.host])

theorem readyBasic (V : Global T) (v : ℕ → ℝ)
    (A : Est φ a' a) (B : Est φ b' b) (C : Est φ c' c) :
    Ready V φ (basic a b c) 0 v {center := a', left := b', right := c'} where
  wt := by
    intro i
    fin_cases i
    · exact A.1
    · exact B.1
    · exact C.1
  center := rfl
  est := A
  first := ⟨_,singleton V (basic a b c) v 1 B.1,B⟩
  second := ⟨_,singleton V (basic a b c) v 2 C.1,C⟩
  alt := by intro _ _ _ _ _ _ _ _ h; cases h

def fromSeven (f : ℕ → Expr) (t : Array ℕ) : Seed :=
  let p := sevenPrice f t
  {center := p.1, left := p.2.1, right := p.2.2}

theorem readySeven (G : Good V h x φ) (v : ℕ → ℝ) {w : ℕ → ℝ} {f : ℕ → Expr}
    (F : ∀ j, Est φ (f j) (w j)) (t : Array ℕ) :
    Ready V φ (basic (sevenA V w) (sevenB V w) (sevenC V w)) 0 v (fromSeven f t) := by
  obtain ⟨A,B,C⟩ := sevenPrice_est G F t
  exact readyBasic V v A B C

def centerSix (t : Expr) (p : ℕ) := gate p (add (constQ (lg 6 1)) t) []
def singleSix (t : Expr) := scale 6 t
def doubleSix (t : Expr) := add (constQ (lg 10 1)) (scale 3 t)

def fromSix (t : Expr) (f : ℕ → Expr) (p q : ℕ) : Seed where
  center := centerSix t p
  left := gate q (singleSix t) (doubleSix t)
  right := doubleSix t
  alt k j two mark side z :=
    some (extra (centerSix t (z[0]?.getD 0)) (singleSix t) (doubleSix t)
      (f k) (f j) two mark side (z.extract 1 z.size))

private lemma est_power {t : ℝ} {e : Expr} (A : Est φ e t) (n : ℕ) :
    Est φ (scale n e) (t^n) := by
  refine ⟨pow_pos A.1 n,?_⟩
  rw [value_scale,Rat.cast_natCast,rightBound,Real.log_pow,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left A.2 (by positivity)

theorem readySix (G : Good V h x φ) {v : ℕ → ℝ} {f : ℕ → Expr}
    (F : ∀ j, Est φ (f j) (v j)) {t : ℝ} {e : Expr} (A : Est φ e t) (p q : ℕ) :
    Ready V φ (marked (Binary.S V (6*t) 1) (t^6) (10*t^3)) 0 v (fromSix e f p q) := by
  have Z (i : ℕ) : Est φ (centerSix e i) (Binary.S V (6*t) 1) := by
    have h₆ := Est.num G.zero 6 (by decide)
    rw [Nat.cast_ofNat] at h₆
    exact Est.gate G i (h₆.mul A) (Est.one φ)
  have E : Est φ (singleSix e) (t^6) := by
    simpa only [singleSix,Nat.cast_ofNat] using est_power A 6
  have D : Est φ (doubleSix e) (10*t^3) := by
    have h₁₀ := Est.num G.zero 10 (by decide)
    simpa only [doubleSix,Nat.cast_ofNat] using h₁₀.mul (est_power A 3)
  refine ⟨?_,rfl,Z p,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact (Z p).1
    · exact E.1
    · exact D.1
    · exact D.1
  · exact ⟨_,shell_left V E.1 D.1 v,Est.gate G q E D⟩
  · exact ⟨_,singleton V (marked (Binary.S V (6*t) 1) (t^6) (10*t^3)) v 3 D.1,D⟩
  · intro k j two mark side z e' hne he
    have he' := Option.some.inj he
    subst e'
    exact extra_est G (fun i => (F i).1) (Z (z[0]?.getD 0)) E D k j
      (F k) (F j) two mark side (z.extract 1 z.size) hne

end Shannon.Ledger
