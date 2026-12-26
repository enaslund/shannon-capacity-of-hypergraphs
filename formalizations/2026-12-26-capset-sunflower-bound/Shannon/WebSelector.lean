module

public import Shannon.WebRank

@[expose] public section

/-!
# The eight early selector formulas

The frequencies and mixture shares affect the affine lower estimate
alone. Removing them leaves a fixed positive expression in the inputs.
-/
namespace Shannon.Web.Selector
open Tensor (Global)
open Target Ledger CapFull CapFull.Term
open CapFull.Lift (Tape scaled plus square half p1 p2 p3 second third)

def initial (r : Tape) :=
  square (r 2) (ordered (r 1) (lit 16) (lit 12)) (slot 1)

def height (r : Tape) :=
  let z := half (r 6) (half (r 5) (half (r 4) (half (r 3) (initial r))))
  plus (r 7) (lit (24/(1-1/128))) (scaled (12/(1-1/128)) z)

def select (r : Tape) :=
  let z := half (r 4) (half (r 3) (initial r))
  let a := frac (r 5)
  let b := frac (r 6)
  let c := frac (r 7)
  let d := frac (r 8)
  sum a (lit (24/(1-1/8))) (sum (b/(1-a)) (scaled (3/7) (slot 0))
    (sum (c/(1-a-b)) (scaled (3/7*0.499/68) (prod (slot 0) (slot 0)))
      (sum (d/(1-a-b-c)) (scaled (12/(1-1/8)) (initial r)) (scaled (12/8/(1-1/8)) z))))

def point (r : Tape) (j : ℕ) (z : Term) :=
  let w := ordered (r j) (lit 1) z
  let second := plus (r (j+1)) (lit 8) (scaled 4 w)
  let kw := prod (slot 0) w
  let a := frac (r (j+2))
  let b := frac (r (j+3))
  let tip := sum a (lit 8) (sum (b/(1-a)) kw (scaled (0.499/8) (prod kw kw)))
  square (r (j+5)) (ordered (r (j+4)) (lit 16) second) tip

def first (r : Tape) (j : ℕ) (z : Term) :=
  half (r (j+8)) (half (r (j+7)) (half (r (j+6)) (point r j z)))

def armT (r : Tape) :=
  let z := first r 0 (scaled (1/96) (slot 1))
  let v := plus (r 9) (scaled ((1-1/8)/96) (slot 2)) (scaled (1/8/8) z)
  let q := frac (r 19)
  let u := frac (r 20)
  sum q (scaled (3/p1) (slot 1))
    (sum (u/(1-q)) (scaled (3*(1-1/8)/(8*p1)) (slot 2))
      (scaled (9/8/(2*p1)) (first r 10 v)))

def twice (r : Tape) (a b : ℚ) (z : Term) :=
  let repeatAt (j : ℕ) (v : Term) :=
    plus (r (j+6)) (scaled a (slot 2)) (scaled b (point r j v))
  repeatAt 8 (repeatAt 1 z)

def armW (r : Tape) :=
  let w := twice r (1/512) (1/64) (second r)
  plus (r 15) (scaled (1344/p2) (second r)) (scaled (84/p2) w)

def armC (r : Tape) :=
  let w := twice r (7/12288) (1/512) (third r)
  plus (r 15) (scaled (5760/p3) (third r)) (scaled (180/p3) w)

def armD (r : Tape) :=
  let z := plus (r 0) (scaled (p3/6144) (slot 1)) (lit ((1-p3)/512))
  let w := twice r (15/98304) (1/4096) z
  let c := 24*32*31/p₄
  plus (r 15) (scaled c z) (scaled (c/64) w)

inductive Role | H | I | T | W | B | C | O | D

def role : ℕ → Role
  | 0 => .H | 1 => .I | 2 => .T | 3 => .W | 4 => .B | 5 => .C | 6 => .O | _ => .D

def program : Role → Tape → Term
  | .H => height
  | .I => select
  | .T => armT
  | .W => armW
  | .B => Lift.armB
  | .C => armC
  | .O => fun r => scaled 6336 (third r)
  | .D => armD

/-- The first slot is the common slope. Two local inputs and one output follow. -/
def indices : Role → ℕ × ℕ × ℕ
  | .H => (36,10,11)
  | .I => (36,10,14)
  | .T => (12,15,16)
  | .W => (17,13,18)
  | .B => (17,10,20)
  | .C => (19,21,22)
  | .O => (19,10,34)
  | .D => (23,35,24)

def line (a : Role) (r : Tape) : CapLedger.Line :=
  let (i,j,k) := indices a
  ⟨10,i,j,k,10,expression (program a r)⟩

def strip : Term → Term
  | .slot i => .slot i
  | .lit q => .lit q
  | .prod a b => .prod (strip a) (strip b)
  | .sum _ a b => .sum 0 (strip a) (strip b)
  | .ordered _ a b => .ordered 0 (strip a) (strip b)
  | .root a => .root (strip a)

noncomputable section
variable {V : Global cap} {h x : ℝ → ℝ} {Y : ℕ → ℝ}

theorem eval_strip (t : Term) (σ : Fin 5 → ℝ) :
    (strip t).eval V σ = t.eval V σ := by
  induction t <;> simp_all only [strip,Term.eval]

set_option maxHeartbeats 1600000 in
theorem invariant (a : Role) (r : Tape) (σ : Fin 5 → ℝ) :
    (program a r).eval V σ = (program a (fun _ => 0)).eval V σ := by
  have hs : strip (program a r) = strip (program a (fun _ => 0)) := by
    cases a <;> rfl
  rw [← eval_strip,hs,eval_strip]

def unlog (x : ℝ) := Real.exp (x * Real.log 2)

theorem recover (x : ℝ) : x = rightBound (unlog x) := by
  rw [unlog,rightBound,Real.log_exp,mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

def inputs (Y : ℕ → ℝ) (a : Role) : Fin 5 → ℝ :=
  let (i,j,k) := indices a
  ![unlog (Y 10),unlog (Y i),unlog (Y j),unlog (Y k),unlog (Y 10)]

/-- These eight identities define the selector prices independently of
the certificate. The output slot is never read by a selector term. -/
def Formulas (V : Global cap) (Y : ℕ → ℝ) : Prop :=
  ∀ a : Role, Y (indices a).2.2 =
    rightBound ((program a (fun _ => 0)).eval V (inputs Y a))

theorem sound (mh : MinProfile (Binary.s V) h x) (defs : Formulas V Y)
    (a : Role) (r : Tape) :
    (line a r).cost h x (rightBound (capacity C3)) Y ≤ 0 := by
  let φ := prices h x (rightBound (capacity C3)) (Y 10) (Y (indices a).1)
    (Y (indices a).2.1) (Y (indices a).2.2) (Y 10)
  have G : Good V h x φ := good_prices mh _ _ _ _ _ _
  have pr (i : ℕ) : 0 < unlog (Y i) := Real.exp_pos _
  have hs : ∀ i, Est φ (unit (i.val+2)) (inputs Y a i) := by
    intro i
    fin_cases i
    · exact CapPrice.slot (pr 10) (recover _)
    · exact CapPrice.slot (pr (indices a).1) (recover _)
    · exact CapPrice.slot (pr (indices a).2.1) (recover _)
    · exact CapPrice.slot (pr (indices a).2.2) (recover _)
    · exact CapPrice.slot (pr 10) (recover _)
  have b := Term.sound G hs (program a r)
  rw [invariant] at b
  exact CapPrice.residual_ok b (defs a)

end
end Shannon.Web.Selector
