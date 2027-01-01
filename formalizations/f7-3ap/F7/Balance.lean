module

public import F7.Linear

/-!
# A finite balance certificate

Choose positive integer multiplicities for the strict linear inequalities.
Equal total coefficients on both sides then give a contradiction. The
elimination routine only proposes multiplicities. The checker verifies
all 21 coordinates independently, including the two omitted pivots.
-/

@[expose] public section
namespace Shannon.Seven.Balance

abbrev Ledger := List (ℕ × Line)

def amount (f : Line → ℕ → ℕ) : Ledger → ℕ → ℕ
  | [] => fun _ => 0
  | (a,t) :: l => fun i => a * f t i + amount f l i

def valid (l : Ledger) : Bool :=
  !l.isEmpty && (l.all fun r => decide (0 < r.1) && r.2.passes) &&
  (List.range 21).all fun i => amount Line.incoming l i == amount Line.outgoing l i

private lemma strict {L : ℕ → ℝ} {l : Ledger} (ok : ∀ r ∈ l, 0 < r.1 ∧ r.2.Separates L)
    (ne : l ≠ []) :
    dot (amount Line.outgoing l) L < dot (amount Line.incoming l) L := by
  induction l with
  | nil => contradiction
  | cons r l ih =>
    obtain ⟨hp, hx⟩ := ok r List.mem_cons_self
    have tail : dot (amount Line.outgoing l) L ≤ dot (amount Line.incoming l) L := by
      by_cases e : l = []
      · subst l; exact le_rfl
      · exact (ih (fun a ha => ok a (List.mem_cons_of_mem _ ha)) e).le
    rw [amount, amount, dot_add, dot_add, dot_smul, dot_smul]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx (Nat.cast_pos.mpr hp)) tail

theorem impossible {L : ℕ → ℝ} {l : Ledger} (ok : valid l)
    (separate : ∀ r ∈ l, r.2.passes → r.2.Separates L) : False := by
  simp only [valid, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨ne,h⟩,bal⟩ := ok
  have lt := strict (L := L) (fun r hr => ⟨(h r hr).1, separate r hr (h r hr).2⟩) (by rintro rfl; contradiction)
  exact lt.ne' (Finset.sum_congr rfl fun i hi => by rw [bal _ (List.mem_range.mpr
    (Finset.mem_range.mp hi))])

/-- Fraction-free elimination followed by back substitution. The final
pivot supplies a common denominator. We subsequently check the proposed
multipliers without relying on any property of this algorithm. -/
def solve : ℕ → ℤ → List (List ℤ) → List ℤ
  | 0, prev, _ => [prev]
  | n+1, prev, rows =>
    let top := rows.headD []
    let pivot := top.headD 0
    let smaller := rows.tail.map fun r =>
      r.tail.zipWith (fun a b => (pivot * a - r.headD 0 * b) / prev) top.tail
    let w := solve n pivot smaller
    let first := -(top.tail.zipWith (· * ·) w).sum / pivot
    first :: w

def pivots := [0,1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,17,18,19]

def ledger (l : List Line) : Ledger :=
  let rows := pivots.map fun i => l.map fun t => (t.outgoing i : ℤ) - t.incoming i
  ((solve 19 1 rows).map Int.natAbs).zip l

theorem refute {L : ℕ → ℝ} {l : List Line} (ok : valid (ledger l))
    (separate : ∀ t ∈ l, t.passes → t.Separates L) : False := by
  apply impossible (L := L) ok
  intro r hr
  exact separate _ (List.of_mem_zip hr).2

end Shannon.Seven.Balance
