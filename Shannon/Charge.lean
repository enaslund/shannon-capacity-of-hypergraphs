module

public import Shannon.Factors
public import Shannon.Finish
public import Shannon.Start
public import Shannon.RankBase

@[expose] public section

/-!
# Charging the binary factors of a completed program

A successful program lower-bounds a product. Subtracting upper estimates
for all its binary factors leaves a lower estimate for the seed. In a
local run the seed is the signed alphabet with weights 12, X, X.
-/

namespace Shannon.Ledger

open Tensor (Graph Global)
open Schedule

def charge (I : Seed) (f : ℕ → Factor) (t : Factor) (p : Program) : Option Expr :=
  (evalTree I (fun j => (f j).ratio) t.ratio p).map fun e =>
    add e (scale (-1) (add t.cost (cost f p.last.size)))

variable {α : Type} {T : Graph} {V : Global T} {h x : ℝ → ℝ} {φ : ℕ → ℝ}
    {B : Base α} {i : α} {v : ℕ → ℝ} {I : Seed}

theorem charge_le [Fintype α] [Nonempty α] (G : Good V h x φ) (R : Ready V φ B i v I)
    {f : ℕ → Factor} (F : ∀ j, Priced V φ (f j) (v j)) {t : Factor} {u : ℝ}
    (U : Priced V φ t u) {p : Program} {e : Expr} (ok : charge I f t p = some e) :
    value φ e ≤ rightBound (B.M.price V B.w) := by
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨a,A,h⟩ := tree_valid G R (f := fun j => (f j).ratio)
    (fun j => (F j).1) U.1 hb
  have hp : 0 < B.M.price V B.w := (R.wt i).trans_le (B.M.lower V B.w i)
  have ht : 0 < Binary.s V u := (Binary.bounds V).pos U.1.1.le
  have hs : 0 < ∏ j ∈ Finset.range p.last.size, Binary.s V (v j) :=
    Finset.prod_pos fun j _ => (Binary.bounds V).pos (F j).1.1.le
  have le := A.2.trans (div_le_div_of_nonneg_right (Real.log_le_log A.1 h)
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
  rw [Real.log_mul ht.ne' (mul_pos hs hp).ne',Real.log_mul hs.ne' hp.ne',add_div,add_div] at le
  simp only [value_add,value_scale,Rat.cast_neg,Rat.cast_one,neg_one_mul]
  have fcost := cost_le F p.last.size
  have tcost := U.2
  unfold rightBound at fcost tcost ⊢
  linarith only [le,fcost,tcost]

def localRun (f : ℕ → ℕ) (t : ℕ) (p : Program) : Local := fun e =>
  (charge {center := constQ (lg 12 1), left := e, right := e}
    (fun j => localFactor (f j)) (localFactor t) p).getD []

theorem localRun_sound (V : Global Target.cap) {h x : ℝ → ℝ} (f : ℕ → ℕ)
    (t : ℕ) (p : Program) : Local.Sound V h x (localRun f t p) := by
  intro φ X e G E
  have hp : 12 ≤ Target.A V 12 X X := Target.signed.lower V ![12,X,X] 0
  refine ⟨lt_of_lt_of_le (by norm_num) hp,?_⟩
  let I : Seed := {center := constQ (lg 12 1), left := e, right := e}
  let F := fun j => localFactor (f j)
  change value φ ((charge I F (localFactor t) p).getD []) ≤ _
  cases ok : charge I F (localFactor t) p with
  | none =>
    change value φ [] ≤ _
    rw [show value φ [] = 0 from rfl,rightBound]
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by norm_num)).le
  | some r =>
    choose v hv using fun j => localFactor_ok G (f j)
    obtain ⟨u,hu⟩ := localFactor_ok G t
    have A : Est φ (constQ (lg 12 1)) 12 := by
      simpa only [Nat.cast_ofNat] using Est.num G.zero 12 (by decide)
    have R : Ready V φ (basic 12 X X) 0 v I := readyBasic V v A E E
    exact charge_le G R hv hu ok

end Shannon.Ledger
