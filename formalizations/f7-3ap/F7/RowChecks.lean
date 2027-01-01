module

public import F7.Rows

/-! # Checking ordinary rows and the two obstruction relations -/

@[expose] public section
namespace Shannon.Seven
open Compare

set_option maxHeartbeats 16000000

private theorem ordinary :
    (List.range 12).all fun i =>
      decide (depth i ≤ 3) && valid (depth i) (rowBits i) (labels i) (rowAtoms i) early := by
  decide +kernel

theorem row_agree {r i j k : ℕ} {x y z : Word} (hr : r < 12)
    (hi : i ∈ labels r) (hj : j ∈ labels r) (hk : k ∈ labels r) (hij : j ≤ i) (hjk : j ≤ k)
    (hx : x ∈ rowCell r i) (hy : y ∈ rowCell r j) (hz : z ∈ rowCell r k)
    (p : ap x y z) : i = j ∧ j = k := by
  obtain ⟨hd, h⟩ := Bool.and_eq_true _ _ |>.mp
    (List.all_eq_true.mp ordinary r (List.mem_range.mpr hr))
  exact agree hij hjk (sound (of_decide_eq_true hd) h hi hj hk hx hy hz p)

theorem front_obstruction {i j k : ℕ} {x y z : Word}
    (hi : i ∈ labels 6) (hj : j ∈ labels 6) (hk : k ∈ labels 6)
    (hx : x ∈ band (frontAtoms i)) (hy : y ∈ band (frontAtoms j)) (hz : z ∈ band (frontAtoms k))
    (p : ap x y z) : frontRel j i k :=
  sound (table := frontBits) (d := 3) le_rfl (by decide +kernel) hi hj hk hx hy hz p

theorem tail_obstruction {i j k : ℕ} {x y z : Word}
    (hi : i ∈ tailIds) (hj : j ∈ tailIds) (hk : k ∈ tailIds)
    (hx : x ∈ band (tailAtoms i)) (hy : y ∈ band (tailAtoms j)) (hz : z ∈ band (tailAtoms k))
    (p : ap x y z) : tailRel j i k :=
  sound (table := tailBits) (d := 3) le_rfl (by decide +kernel) hi hj hk hx hy hz p

theorem ordinary_rule (M : Market) {i : ℕ} (hi : i < 12) :
    ((labels i).map fun k => M.price (pool (row i k).j) * δ ^ (row i k).p.length).sum ≤
      M.price (pool i) := by
  rw [pool_eq hi]
  exact M.ordered id (rowCell i) List.nodup_range
    (fun _ hk => row_inside hi hk) (fun _ hk => row_price M hi hk)
    (fun _ ha _ hb _ hc hab hbc _ hx _ hy _ hz => row_agree hi ha hb hc hab hbc hx hy hz)

end Shannon.Seven
