module

public import Shannon.SlopeCheck

@[expose] public section

/-!
# Parameters for the two constructions

The first construction is run twice, with distinct prices for the
first test. Only its fee multiplier changes.
-/

namespace Shannon.Row.Settings
open Set Rebate

/-- The threshold is the input at which the length becomes one. -/
def make (B g threshold β E K η μ κ c t : Exact) : Params :=
  ⟨B,g,1-β-(B+g)*threshold-1/3,β-2/3,E,K,η,μ*(β-2/3),κ,c,t⟩

def primary (μ : Exact) :=
  make (13636/10000) (2434/10000) (-611/10000) (6964/10000) (876/10000)
    (28675/10000) (4448/10000) μ (16/1000) (11688/10000) (8904/10000)

def secondary :=
  make (142/100) (113/1000) (-545/10000) (6988/10000) (887/10000)
    (27514/10000) (419/1000) (93/10) 0 (11662/10000) 1

def first := primary (1008/100)
def second := primary (1037/100)

def broad : Window := ⟨-39/100,-7/100,14/1000,272/1000⟩
def narrow : Window := ⟨-38/100,-17/100,16/1000,33/100⟩

def start₁ := (14/1000 : Exact)
def start₂ := secondary.M 0 - secondary.slope*(3*secondary.d)
def rate₂ := secondary.M 1-secondary.M 0

theorem first_proper : first.Proper := by
  constructor <;> norm_num [first,primary,make]

theorem second_proper : second.Proper := by
  constructor <;> norm_num [second,primary,make]

theorem secondary_proper : secondary.Proper := by
  constructor <;> norm_num [secondary,make]

local macro "resolve_params" : tactic =>
  `(tactic| norm_num [Law.short,Law.firstFee,Law.fee,Law.μ,Law.Φ,Law.C,Law.M,Law.slope,
      Law.L,Law.b,Law.β,Law.A,Params.Proper.law,first,second,primary,secondary,make,
      inputs,widths,Rebate.limit,broad,narrow] at *)

local macro "clear_rows" : tactic =>
  `(tactic| (constructor <;> intros <;> resolve_params <;> grind))

set_option maxHeartbeats 800000 in
theorem first_clear : first_proper.law.Clear := by clear_rows

set_option maxHeartbeats 800000 in
theorem second_clear : second_proper.law.Clear := by clear_rows

set_option maxHeartbeats 800000 in
theorem secondary_clear : secondary_proper.law.Clear := by clear_rows

theorem first_start : Start first_proper.law := by constructor <;> resolve_params

theorem second_start : Start second_proper.law := by constructor <;> resolve_params

theorem secondary_start : Start secondary_proper.law := by constructor <;> resolve_params

def Primary (R : Formula) := ∀ x, R.real.finish x = 0.014
def Secondary (R : Formula) := ∀ x, R.real.finish x = 1925041/1875000000-0.2813208*x

theorem primary_finish {R : Formula} (a : R.start = start₁) (b : R.rate = 0) :
    Primary R := by intro x; norm_num [Rebate.finish,Formula.real,a,b,start₁]

theorem secondary_finish {R : Formula} (a : R.start = start₂) (b : R.rate = rate₂) :
    Secondary R := by intro x; norm_num [Rebate.finish,Formula.real,a,b,start₂,rate₂,secondary,make,sub_eq_add_neg]

local macro "window " h:ident : tactic =>
  `(tactic| (constructor <;> intros <;> (try simp only [Rebate.limit, ($h)] at *) <;>
    resolve_params <;> grind))

theorem first_window {R : Formula} (hc : Primary R) :
    broad.Conditions R first_proper := by unfold Primary at hc; window hc

theorem second_window {R : Formula} (hc : Primary R) :
    broad.Conditions R second_proper := by unfold Primary at hc; window hc

theorem secondary_window {R : Formula} (hc : Secondary R) :
    narrow.Conditions R secondary_proper := by unfold Secondary at hc; window hc

local macro "smoothness " a:ident b:ident : tactic =>
  `(tactic| (refine ⟨$a,?_,?_,?_,?_,?_⟩ <;> intros <;>
    (try simp only [($b)] at *) <;> resolve_params <;>
    (try simp only [abs_eq_max_neg]) <;> grind))

theorem first_smooth {R : Formula} (hs : R.real.Regular) (hc : Primary R) :
    R.real.Smooth first_proper.law := by unfold Primary at hc; smoothness hs hc

theorem second_smooth {R : Formula} (hs : R.real.Regular) (hc : Primary R) :
    R.real.Smooth second_proper.law := by unfold Primary at hc; smoothness hs hc

theorem secondary_smooth {R : Formula} (hs : R.real.Regular) (hc : Secondary R) :
    R.real.Smooth secondary_proper.law := by unfold Secondary at hc; smoothness hs hc

end Shannon.Row.Settings
