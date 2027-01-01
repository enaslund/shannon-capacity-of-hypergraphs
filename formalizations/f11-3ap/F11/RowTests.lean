module

public import F11.Rows
public import F11.RowCheck
public import F11.GuardData

/-! The physical order and its connection to the three one-digit transitions. -/

@[expose] public section
namespace Shannon.F11
open Data

def path (i : ℕ) (p : Point) (j : ℕ) : Bool :=
  (arcs0 i).any fun a => a.1 == p.x.val && coeff a.2 == 1 &&
    (arcs1 (state a.2)).any fun b => b.1 == p.y.val && coeff b.2 == 1 &&
      (arcs2 (state b.2)).any fun c => c.1 == p.z.val && c.2 == j

def regular (i : ℕ) (b : Block) : Bool :=
  decide (b.dest < 47) && coeff b.tag != 0 &&
    if i == 17 then b.tests.all fun p => firstDigits.contains p.x
    else match b with
      | .short => false
      | .full _ _ j => b.tests.all fun p => path i p j

def rowTest (i : ℕ) :=
  !(row i).isEmpty && (row i).all (regular i) && Overlap.scan guards0 (row i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
theorem rows_checked : ∀ i : Fin 47, rowTest i = true := by
  intro i
  fin_cases i <;> decide +kernel

lemma row_info {i : ℕ} (hi : i < 47) :
    row i ≠ [] ∧ (∀ b ∈ row i, regular i b = true) ∧ Ordered guards0 (row i) := by
  have h := rows_checked ⟨i,hi⟩
  simp only [rowTest,Bool.and_eq_true,List.all_eq_true] at h
  exact ⟨fun e => by simp [e] at h,h.1.2,Overlap.ordered_of_scan h.2⟩

end Shannon.F11
