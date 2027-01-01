module

public import F7.Balance
public import F7.SwitchChecks
public import F7.Chain

/-! # The twenty simultaneous inequalities -/

@[expose] public section
namespace Shannon.Seven

def ordinaryIds : List ℕ := [0,1,2,3,4,5,6,7,9,10,11]

def budgetIds : List ℕ := [16,17,18,19,20]

/-- The radix is chosen separately to keep the integers small. Each
rule includes a check that its coefficients fit the chosen radix. -/
def tests : List Line :=
  (ordinaryIds.map fun i => (ordinary i).line (2^640)) ++
  [(Game.rule .single false).line (2^1536),
   (Game.rule .pair false).line (2^1792),
   (Game.rule .triple false).line (2^1664),
   (Game.rule .triple true).line (2^1664)] ++
  (budgetIds.map fun i => (Control.rule i).line (2^2816))

theorem no_market (check : Balance.valid (Balance.ledger tests)) (M : Market) : False := by
  obtain ⟨X, hx, budget⟩ := Control.prices_exist M
  let L := direction trial (prices M X)
  have sep {R : Rule} (B : ℕ) (h : R.Holds (prices M X)) :
      (R.line B).passes → (R.line B).Separates L :=
    Rule.separates (prices_pos M (fun i _ _ => hx i)) (direction_zero M X) h
  apply Balance.refute (L := L) check
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have bound : ordinaryIds.all fun i => decide (i < 12) := by decide
      exact sep _ (ordinary_holds M X (of_decide_eq_true (List.all_eq_true.mp bound _ hi)))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> exact sep _ (Game.holds M hx _ _)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    have bound : budgetIds.all fun i => decide (16 ≤ i ∧ i ≤ 20) := by decide
    obtain ⟨h₁, h₂⟩ := of_decide_eq_true (List.all_eq_true.mp bound _ hi)
    exact sep _ (budget _ h₁ h₂)

end Shannon.Seven
