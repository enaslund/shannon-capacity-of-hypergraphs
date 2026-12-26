module

public import Shannon.Program

@[expose] public section

/-!
# Closing one or three schedules against the same product price
-/
namespace Shannon.Ledger
open Schedule
open Tensor (Global Graph)

inductive Ending
  | plain (n l r : ℕ)
  | paired (n l r b c sr pr se pe : ℕ)

def Ending.size : Ending → ℕ
  | .plain n _ _ => n
  | .paired n .. => n+2

def getArm (s : Slot) (J : Finset ℕ) (m : Option ℕ) (b : Bool) : Option Expr :=
  if s.J = J ∧ s.mark = m ∧ s.side = b then some s.price else none

def arms (I : Seed) (f : ℕ → Expr) (read : ℕ → Slot) : Ending → Option (Expr × Expr)
  | .plain n l r => do
    let m := (read l).mark
    let a ← getArm (read l) (Finset.range n) m false
    let b ← getArm (read r) (Finset.range n) m true
    return (a,b)
  | .paired n l r b c sr pr se pe => do
    let J := Finset.range n
    let e := n
    let d := n+1
    let L ← getArm (read l) (insert e J) (some e) false
    let R ← getArm (read r) (insert e J) (some e) true
    let M ← getArm (read b) (insert d J) (some d) false
    let N ← getArm (read c) (insert d J) none true
    return (gate pe (add (f e) M) (mixture (min se (10^12)) (add (f e) I.center) N),
      gate pr (add (f d) R) (mixture (min sr (10^12)) (add (f d) I.center) L))

variable {α : Type} {T : Graph} {V : Global T} {φ : ℕ → ℝ} {h x : ℝ → ℝ}
    {B : Base α} {i : α} {v : ℕ → ℝ} {I : Seed} {f : ℕ → Expr}

lemma getArm_valid {s : Slot} (H : s.Valid V φ B v)
    {J : Finset ℕ} {m : Option ℕ} {b : Bool} {e : Expr} (he : getArm s J m b = some e) :
    ∃ r, B.Arm v V J m (role b) r ∧ Est φ e r := by
  unfold getArm at he
  split at he
  next h =>
    obtain ⟨rfl,rfl,rfl⟩ := h
    cases he
    exact H
  contradiction

variable [Fintype α] [Nonempty α]

lemma arms_valid (G : Good V h x φ) (R : Ready V φ B i v I)
    (F : ∀ j, Est φ (f j) (v j)) {read : ℕ → Slot}
    (H : ∀ j, (read j).Valid V φ B v) {z : Ending} {a b : Expr}
    (ok : arms I f read z = some (a,b)) :
    ∃ s t, Est φ a s ∧ Est φ b t ∧ signedCost V (B.w i) s t ≤
      (∏ j ∈ Finset.range z.size, Binary.s V (v j)) * B.M.price V B.w := by
  have hv (j) := (F j).1
  cases z with
  | plain n l r =>
    simp only [arms,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨_,hl,_,hr,rfl,rfl⟩ := ok
    obtain ⟨s,K,S⟩ := getArm_valid (H _) hl
    obtain ⟨t,L,U⟩ := getArm_valid (H _) hr
    exact ⟨s,t,S,U,Base.close_arm hv R.wt (Base.center i (R.wt i) R.center _ _) K L⟩
  | paired n l r b c sr pr se pe =>
    simp only [arms,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨_,hl,_,hr,_,hb,_,hc,h₁,h₂⟩ := ok
    cases h₁
    cases h₂
    obtain ⟨_,L,hL⟩ := getArm_valid (H _) hl
    obtain ⟨_,U,hU⟩ := getArm_valid (H _) hr
    obtain ⟨_,M,hM⟩ := getArm_valid (H _) hb
    obtain ⟨_,N,hN⟩ := getArm_valid (H _) hc
    have prf := Base.paired_price hv R.wt i R.center (by omega) (by simp) (by simp) L U M N
    rw [Finset.insert_comm,← Finset.range_add_one,← Finset.range_add_one] at prf
    exact ⟨_,_,Est.gate G pe ((F n).mul hM)
      (Est.mix G.zero se ((F n).mul R.est) hN),Est.gate G pr ((F (n+1)).mul hU)
      (Est.mix G.zero sr ((F (n+1)).mul R.est) hL),prf⟩

structure Program where
  code : List Instruction
  last : Ending
  share : ℕ
  gate : ℕ

def evalTree (I : Seed) (f : ℕ → Expr) (t : Expr) (p : Program) : Option Expr := do
  let s := execute I f (initial I) p.code
  let (a,b) ← arms I f (fetch I s) p.last
  return gate p.gate (add t b) (mixture (min p.share (10^12)) (add t I.center) a)

theorem tree_valid (G : Good V h x φ) (R : Ready V φ B i v I)
    (F : ∀ j, Est φ (f j) (v j)) {u : ℝ} {t : Expr} (U : Est φ t u)
    {p : Program} {e : Expr} (ok : evalTree I f t p = some e) :
    ∃ a, Est φ e a ∧ a ≤ Binary.s V u *
      ((∏ j ∈ Finset.range p.last.size, Binary.s V (v j)) * B.M.price V B.w) := by
  simp only [evalTree,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨⟨a,b⟩,he,rfl⟩ := ok
  have H := fetch_valid R (execute_valid G R F p.code)
  obtain ⟨s,t,A,D,hp⟩ := arms_valid G R F H he
  refine ⟨_,Est.gate G p.gate (U.mul D) (Est.mix G.zero p.share (U.mul R.est) A),?_⟩
  exact (terminal V R.est.1 A.1 D.1 U.1).trans
    (mul_le_mul_of_nonneg_left hp (V.pos _).le)

end Shannon.Ledger
