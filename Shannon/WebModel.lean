module

public import Shannon.Web

@[expose] public section

/-!
# Concrete prices for the remaining capset comparisons

All selectors and their signed returns are evaluated in order. In
particular there is no price to be fitted from the numerical data.
-/
noncomputable section
namespace Shannon.Web.Model
open Tensor (Global)
open Target Selector Flags Layer.Active
attribute [local instance] Shannon.Flags.wordModule

variable (V : Global cap) (k : ℝ)

/-- Inputs are logarithms. Only slots zero, one and two occur in a program. -/
def selectPrice (a : Role) (x y : ℝ) :=
  (program a (fun _ => 0)).eval V ![unlog (rightBound k), unlog x, unlog y, 1, 1]

def pair (u : ℝ) := A V 12 u u

def H := selectPrice V k .H (rightBound (tip V)) (rightBound k)
def M := 12/128 + (1-1/128)*pair V (H V k)
def a := pair V (9*M V k/2)
def I := selectPrice V k .I (rightBound (tip V)) (rightBound k)
def i := pair V (I V k)
def T := selectPrice V k .T (rightBound (M V k)) (rightBound (i V k))
def t := pair V (T V k)
def W := selectPrice V k .W (rightBound (t V k)) (rightBound (a V k))
def s := pair V (W V k)
def B := selectPrice V k .B (rightBound (t V k)) (rightBound k)
def b := pair V (B V k)
def C := selectPrice V k .C (rightBound (s V k)) (rightBound (b V k))
def c := pair V (C V k)
def O := selectPrice V k .O (rightBound (s V k)) (rightBound k)
def o := pair V (O V k)
def D := selectPrice V k .D (rightBound (c V k)) (rightBound (o V k))
def d := pair V (D V k)

def scalar : ℕ → ℝ
  | 11 => H V k
  | 12 => M V k
  | 13 => a V k
  | 14 => I V k
  | 15 => i V k
  | 16 => T V k
  | 17 => t V k
  | 18 => W V k
  | 19 => s V k
  | 20 => B V k
  | 21 => b V k
  | 22 => C V k
  | 23 => c V k
  | 24 => D V k
  | 25 => d V k
  | 26 => input V (d V k) 0
  | 27 => atRank V (d V k) 1
  | 28 => input V (d V k) 1
  | 29 => atRank V (d V k) 2
  | 30 => input V (d V k) 2
  | 31 => atRank V (d V k) 3
  | 32 => input V (d V k) 3
  | 33 => atRank V (d V k) 4
  | 34 => O V k
  | 35 => o V k
  | _ => 1

def logs (j : ℕ) := rightBound (scalar V k j)
def prices := price V k (logs V k)

set_option maxHeartbeats 1800000 in
theorem formulas : Formulas V (prices V k) := by
  intro a
  cases a <;> rfl

def fraction := CapFull.active 5 (adjust (d V k))

def RankFive : Prop :=
  (0 ≤ fraction V k ∧ fraction V k ≤ 1/2) ∧
    ∀ (ι : Type) [Fintype ι], Bound (ι → F) V 5 (fraction V k)

theorem seed (good : RankFive V k) : Seed V (prices V k) := by
  have hd : 12 ≤ d V k := signed.lower V ![12,D V k,D V k] 0
  refine ⟨d V k,hd,good.1,good.2,?_,?_⟩
  · intro n hn
    interval_cases n <;> rfl
  · intro n hn
    interval_cases n <;> rfl

end Shannon.Web.Model
