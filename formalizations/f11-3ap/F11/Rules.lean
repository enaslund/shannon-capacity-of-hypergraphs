module

public import F11.Balance

/-!
# Weighted inequalities between monomials

Each rule compares the sum of its outputs at one time to a single input
at the next time. All reference coordinates have denominator U, so all
reference monomials can be put over U^4. A term may carry any integer
weight up to its scaled reference value, by specifying the excess to drop.
-/

@[expose] public section
namespace Shannon.F11.Flow

structure Term where
  mult : ℕ
  vars : List ℕ
  drop : ℕ

structure Rule where
  scale : ℕ
  input : List ℕ
  output : List Term

def U : ℕ := 10^40

def Small (r : Rule) : Prop :=
  r.input.length ≤ 4 ∧ ∀ t ∈ r.output, t.vars.length ≤ 4

instance (r : Rule) : Decidable (Small r) := by unfold Small; infer_instance

noncomputable def mon (x : ℕ → ℝ) (s : List ℕ) : ℝ := (s.map x).prod

def Fits (x y : ℕ → ℝ) (r : Rule) : Prop :=
  (r.output.map fun t => t.mult * mon x t.vars).sum ≤ mon y r.input

variable (ref : ℕ → ℕ)

def num (s : List ℕ) : ℕ := (s.map ref).prod * U^(4-s.length)

def weight (r : Rule) (t : Term) : ℕ := r.scale * t.mult * num ref t.vars - t.drop

def mass (r : Rule) := (r.output.map (weight ref r)).sum

def debt (r : Rule) := r.scale * num ref r.input

def left (d : ℕ) (r : Rule) := mass ref r * encoding d r.input

def right (d : ℕ) (r : Rule) :=
  (r.output.map fun t => weight ref r t * encoding d t.vars).sum

noncomputable section

def incoming (x : ℕ → ℝ) (r : Rule) := mass ref r * (r.input.map x).sum

def outgoing (x : ℕ → ℝ) (r : Rule) :=
  (r.output.map fun t => weight ref r t * (t.vars.map x).sum).sum

variable {ref} {d : ℕ} {rs : List Rule}

/-- A compact certificate of strict gain and stationarity in the first d coordinates. -/
structure Certificate (ref : ℕ → ℕ) (d : ℕ) (rs : List Rule) : Prop where
  small : ∀ r ∈ rs, Small r
  gain : (rs.map (debt ref)).sum < (rs.map (mass ref)).sum
  bound : (rs.map (mass ref)).sum * 4 < radix
  balance : (rs.map (left ref d)).sum = (rs.map (right ref d)).sum

theorem Certificate.conserve (c : Certificate ref d rs) {x : ℕ → ℝ}
    (hx : ∀ i, d ≤ i → x i = 0) :
    (rs.map (incoming ref x)).sum = (rs.map (outgoing ref x)).sum := by
  refine Represents.eq (d := d) (x := x) ?_ ?_ c.bound c.balance
  · rw [← List.sum_map_mul_right]
    exact Represents.sum fun r hr => (Represents.word hx (c.small r hr).1).mul _
  · rw [← List.sum_map_mul_right]
    refine Represents.sum fun r hr => ?_
    unfold mass right outgoing
    rw [← List.sum_map_mul_right]
    exact Represents.sum fun t ht => (Represents.word hx ((c.small r hr).2 t ht)).mul _

end
end Shannon.F11.Flow
