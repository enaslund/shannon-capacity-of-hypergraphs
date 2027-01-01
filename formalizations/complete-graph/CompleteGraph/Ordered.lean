module

public import CompleteGraph.Gap

@[expose] public section

/-!
# Ordered words and the same optimal sunflower constant

For the ordered relation the new singleton must be the greatest letter.
A code for it is a code for the complete hypergraph. The reverse direction
at the level of the supremum only needs the binary substitution.
-/

noncomputable section
namespace Shannon.Complete
open Tensor Target Signed Filter

/-- Constant triples and triples with a unique maximum. -/
def O (n : ℕ) : Weak (Fin n) := fun x y z =>
  (x = y ∧ y = z) ∨ (y < x ∧ z < x) ∨ (x < y ∧ z < y) ∨ (x < z ∧ y < z)

/-- Capacity of the ordered relation. -/
def o (n : ℕ) : ℝ := capacity (O n)

theorem O_diag {n : ℕ} (x : Fin n) : O n x x x := Or.inl ⟨rfl,rfl⟩

theorem K_to_O {n : ℕ} {x y z : Fin n} (h : K n x y z) : O n x y z := by
  unfold K at h
  unfold O
  omega

theorem one_le_o (n : ℕ) [NeZero n] : 1 ≤ o n := one_le_capacity O_diag

theorem o_pos (n : ℕ) [NeZero n] : 0 < o n := zero_lt_one.trans_le (one_le_o n)

theorem o_le_k (n : ℕ) [NeZero n] : o n ≤ k n := by
  apply capacity_le (k_pos _).le
  intro d hd ι f w hw
  have hex : IsCode (K n) w := fun i j l h => hw i j l fun c => K_to_O (h c)
  exact hex.card_le_capacity_pow diag hd

theorem o_one : o 1 = 1 := le_antisymm ((o_le_k _).trans_eq k_one) (one_le_o _)

theorem o_two : o 2 = F 1 := by
  have : O 2 = S2 := by
    funext x y z
    apply propext
    revert x y z
    unfold O S2
    decide
  rw [o,this,F_one]

def orderedGraph (n : ℕ) [NeZero n] : Graph :=
  ⟨⟨Fin n, O n, O_diag, fun _ => 1⟩, (0 : Fin n), by exact zero_lt_one⟩

private def addLast (n : ℕ) : Fin n ⊕ Unit → Fin (n+1)
  | .inl i => i.castSucc
  | .inr _ => Fin.last n

private def lastReading (n : ℕ) [NeZero n] :
    Weighted.Reading (pair true (orderedGraph n) (atom 1 zero_lt_one)).val
      (orderedGraph (n+1)).val where
  word := addLast n
  projects := by
    change ∀ x y z : Fin n ⊕ Unit, O (n+1) (addLast n x) (addLast n y) (addLast n z) → _
    have no (i : Fin n) : ¬Fin.last n < i.castSucc := (Fin.castSucc_lt_last i).not_gt
    have ne (i : Fin n) : Fin.last n ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
    rintro (x|x) (y|y) (z|z) <;>
      simp [addLast, O, pair, orderedGraph, atom, Weighted.atom, Weighted.pair,
        no, ne, Fin.castSucc_lt_last]
  weights := by rintro (_|_) <;> rfl

theorem ordered_step (n : ℕ) [NeZero n] : F (o n) ≤ o (n+1) := by
  obtain ⟨W⟩ := global_exists (orderedGraph (n+1))
  refine le_trans (F_le W _) ?_
  change _ ≤ capacity (orderedGraph (n+1)).val.H
  rw [← W.exact_unweighted (fun _ => rfl)]
  refine le_trans (s_pair W (o_pos n) zero_lt_one ?_ ?_) (W.transport _ _ (lastReading n))
  · exact W.dominate (orderedGraph n) fun _ => rfl
  · rw [W.atom_value, NNReal.coe_one]

theorem o_strict_step (n : ℕ) [NeZero n] : o n < o (n+1) := by
  apply lt_of_lt_of_le _ (ordered_step n)
  apply (le_F _).lt_of_ne
  intro h
  exact ((EReal.coe_le_coe (o_le_k n)).trans_lt (k_lt_c₃ n)).not_ge
    ((fixed_iff_c₃_le (o_pos _).le).mp h.symm)

theorem o_mono {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) : o n ≤ o m := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    have : NeZero i := ⟨(hn.trans_le hi).ne'⟩
    exact ih.trans (o_strict_step i).le

theorem c₃_eq_ordered : c₃ = ⨆ n : ℕ, (o (n+1) : EReal) :=
  c₃_eq_of_step one_le_o ordered_step o_le_k

theorem tendsto_o : Tendsto (fun n => (o n : EReal)) atTop (nhds c₃) := by
  rw [c₃_eq_ordered]
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact tendsto_atTop_iSup (monotone_nat_of_le_succ fun n =>
    EReal.coe_le_coe (o_strict_step (n+1)).le)

end Shannon.Complete
