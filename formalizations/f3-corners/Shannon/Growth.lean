module

public import Shannon.TernaryCorners

/-!
# The maximum size of a corner-free set

Transposing an indexed code gives the two vectors of a point. Conversely,
indexing by the points of a corner-free set gives a code of the same size.
This identifies the supremum of the code rates with the limit for sets.
-/

@[expose] public section
namespace Shannon.TernaryCorner
open Filter Topology

/-- The maximum number of points in dimension n. -/
noncomputable def r (n : ℕ) : ℕ :=
  sSup {m | ∃ s : Finset ((Fin n → Trit) × (Fin n → Trit)), CornerFree s ∧ s.card = m}

variable {n : ℕ}

private theorem bounded (n : ℕ) : BddAbove
    {m | ∃ s : Finset ((Fin n → Trit) × (Fin n → Trit)), CornerFree s ∧ s.card = m} := by
  refine ⟨Fintype.card ((Fin n → Trit) × (Fin n → Trit)), ?_⟩
  rintro _ ⟨s, _, rfl⟩
  exact Finset.card_le_univ s

/-- Every corner-free set gives an indexed code. -/
theorem CornerFree.code {s : Finset ((Fin n → Trit) × (Fin n → Trit))} (hs : CornerFree s) :
    IsCode corner (n := n) (fun i : s => fun k => (i.val.1 k, i.val.2 k)) := by
  intro a b c h
  have ex : a.val.1 = b.val.1 := funext fun k => (h k).1
  have ey : a.val.2 = c.val.2 := funext fun k => (h k).2.1
  have ez : b.val.1 + b.val.2 = c.val.1 + c.val.2 := funext fun k => (h k).2.2
  rw [← ex, ← ey] at ez
  have d : b.val.2 - a.val.2 = 0 := hs a.val.1 a.val.2 _ a.property
    (by rw [← add_sub_assoc, ez, add_sub_cancel_right, ey]; exact c.property)
    (by rw [add_sub_cancel, ex]; exact b.property)
  rw [sub_eq_zero.mp d] at ez
  have ab : a = b := Subtype.ext (Prod.ext ex (sub_eq_zero.mp d).symm)
  exact ⟨ab, ab.symm.trans (Subtype.ext (Prod.ext (add_right_cancel ez) ey))⟩

/-- The growth rate defined by finite sets agrees with the supremum over codes. -/
theorem growth :
    Tendsto (fun n : ℕ => (r n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (capacity corner)) := by
  have one (n) : 1 ∈ {m | ∃ s : Finset ((Fin n → Trit) × (Fin n → Trit)),
      CornerFree s ∧ s.card = m} := by
    refine ⟨{(0, 0)}, ?_, by simp⟩
    simp [CornerFree]
    rintro _ _ d rfl rfl hd
    simp at hd
    exact fun _ _ _ => hd
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases h : 1 ≤ b
    · filter_upwards [eventually_gt_atTop 0, large_sets h hb] with n hn hx
      obtain ⟨s, hs, hc⟩ := hx
      apply lt_of_pow_lt_pow_left₀ n (by positivity)
      rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne']
      exact hc.trans_le (Nat.cast_le.mpr (le_csSup (bounded n) ⟨_, hs, rfl⟩))
    filter_upwards with n
    exact (lt_of_not_ge h).trans_le (Real.one_le_rpow (by
      exact_mod_cast le_csSup (bounded n) (one n)) (by positivity))
  · intro b hb
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨s, hs, h⟩ := Nat.sSup_mem ⟨_, one n⟩ (bounded n)
    have : (r n : ℝ) ^ (n⁻¹ : ℝ) ∈ rates corner := by
      refine ⟨n, hn, s, inferInstance, _, hs.code, ?_⟩
      rw [Fintype.card_coe, h]
      rfl
    exact (le_csSup (rates_bounded corner_diag) this).trans_lt hb

end Shannon.TernaryCorner
