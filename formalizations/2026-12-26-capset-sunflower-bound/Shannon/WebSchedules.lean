module

public import Shannon.WebBox
public import Shannon.Crown

@[expose] public section

/-!
# Signed products at the prices of the extended ledger

Each row carries its own physical schedule. The same verification covers
the two seven-coordinate sources and every return of the extended recursion.
-/
namespace Shannon.Web
open Ledger CapPrice Target Target.Nested
open CapFull (qlog_ok join_ok)
open Tensor (Global)

/-- The first two sources have a distinguished digit. The remaining
sources use consecutive input and output prices from the selector table. -/
def schedule (l : Ledger.Line) : CapLedger.Line :=
  let t := readProduct l.left
  match l.arg 1 with
  | 0 => ⟨0,1,2,2,4,CapTree.tree t⟩
  | 1 => ⟨0,3,4,2,4,CapTree.tree t⟩
  | 11 => ⟨11,12,0,0,0,CapFull.projected t⟩
  | 12 => ⟨12,13,0,0,0,signedRow 9 2 t⟩
  | j =>
    let i := 14 + 2 * ((j-13) % 11)
    ⟨i,i+1,0,0,0,signedRow 1 1 t⟩

/-- Charge a residual coefficient at the adverse end of its actual interval. -/
def settle (j : ℕ) (low : Bool) : CapLedger.Line :=
  let i := if 11 ≤ j ∧ j ≤ 35 then j else 11
  let b := Model.band i
  ⟨i,0,0,0,0,if low then CapPrice.residual (CapFull.qlog b.1) 2
    else add (unit 2) (CapFull.qlog b.2⁻¹)⟩

def paid (s : Ledger.Row) :=
  let l := Ledger.line s
  let row := if l.arg 1 = 55 then settle (l.arg 2) (l.arg 3 == 1)
    else if l.left.isEmpty then body l
    else if l.right.isEmpty then schedule l else Weave.crown l
  row.scale ((l.arg 0:ℚ) / 10^70)

def decode (s : List Ledger.Row) :=
  (s.map fun l => Task.spawn fun _ => paid l).map Task.get

theorem decode_eq (s : List Ledger.Row) :
    decode s = s.map paid := by
  simp only [decode, List.map_map]
  rfl

namespace Model
variable {V : Global cap} {k : ℝ} {h x : ℝ → ℝ}

private lemma eitherSide {φ : ℕ → ℝ} {a b : Expr}
    (lo : value φ (CapPrice.residual a 2) ≤ 0) (hi : value φ (add (unit 2) b) ≤ 0)
    (low : Bool) :
    value φ (if low then CapPrice.residual a 2 else add (unit 2) b) ≤ 0 := by
  cases low
  · exact hi
  · exact lo

private theorem interval {φ : ℕ → ℝ} {a b : ℚ} {v : ℝ}
    (z : φ 0 = 1) (p : φ 2 = rightBound v) (h : Interval.Holds v (a,b))
    (ha : 1 ≤ a) (low : Bool) :
    value φ (if low then CapPrice.residual (CapFull.qlog a) 2
      else add (unit 2) (CapFull.qlog (b⁻¹))) ≤ 0 := by
  have ap := zero_lt_one.trans_le ha
  have hp := (Rat.cast_pos.mpr ap).trans_le h.2.1
  have bp : 0 < b := Rat.cast_pos.mp (hp.trans_le h.2.2)
  have mono {x y : ℝ} (hx : 0 < x) (hle : x ≤ y) : rightBound x ≤ rightBound y :=
    div_le_div_of_nonneg_right (Real.log_le_log hx hle) (Real.log_pos (by norm_num)).le
  have inv : rightBound ((↑(b⁻¹) : ℝ)) = -rightBound b := by
    rw [Rat.cast_inv,rightBound,Real.log_inv,neg_div]; rfl
  have lo : Est φ (CapFull.qlog a) v :=
    ⟨hp,(qlog_ok z ap).2.trans (mono (Rat.cast_pos.mpr ap) h.2.1)⟩
  have hi : value φ (CapFull.qlog (b⁻¹)) ≤ -rightBound b :=
    (qlog_ok z (inv_pos.mpr bp)).2.trans_eq inv
  have aux (e : Expr) (he : value φ e ≤ -rightBound b) :
      value φ (add (unit 2) e) ≤ 0 := by
    rw [value_add,value_unit,p]
    exact (add_le_add (mono hp h.2.2) he).trans_eq (add_neg_cancel _)
  exact eitherSide (a := CapFull.qlog a) (b := CapFull.qlog (b⁻¹)) (residual_ok lo p) (aux _ hi) low

theorem settle_ok (hk : k ∈ Set.Icc (0.096354:ℝ) 0.25) (j : ℕ) (low : Bool) :
    (settle j low).cost h x (rightBound (capacity C3)) (prices V k) ≤ 0 := by
  let i := if 11 ≤ j ∧ j ≤ 35 then j else 11
  have hi : 11 ≤ i ∧ i ≤ 35 := by unfold i; split <;> omega
  have pr : prices V k i = rightBound (scalar V k i) := by
    simp [prices,price,show ¬ i ≤ 10 by omega,show i ≠ 36 by omega,logs]
  obtain ⟨hh,ha,_⟩ := scalar_box (V := V) hk i
  let y := prices V k
  let φ := Ledger.prices h x (rightBound (capacity C3)) (y i) (y 0) (y 0) (y 0) (y 0)
  exact interval (φ := φ) (v := scalar V k i) (a := (band i).1) (b := (band i).2)
    rfl pr hh ha low

private lemma pos {x : ℝ} {a b : ℚ} (hx : Interval.Holds x (a,b))
    (ha : 0 < a) : 0 < x :=
  lt_of_lt_of_le (Rat.cast_pos.mpr ha) hx.2.1

private theorem projected {φ : ℕ → ℝ} (G : Good V h x φ) (h₀ : 0 < H V k)
    (h₁ : φ 2 = rightBound (H V k)) (h₂ : φ 3 = rightBound (M V k))
    (t : ProductInput) : value φ (CapFull.projected t) ≤ 0 := by
  have A := localRun_sound V t.atPos t.term t.prog _ _ _ G (slot h₀ h₁)
  have b := (qlog_ok G.zero (by norm_num : (0:ℚ) < 1-1/128)).mul A
  have c := qlog_ok G.zero (by norm_num : (0:ℚ) < 12/128)
  apply residual_ok (join_ok G.zero 0.997773508 b c)
  rw [h₂,M,add_comm]
  push_cast
  rfl

set_option maxHeartbeats 2400000 in
private theorem ordinary (hk : k ∈ Set.Icc (0.096354:ℝ) 0.25) (n : ℕ) (hn : n < 11) :
    0 < scalar V k (14 + 2*n) ∧
      pair V (scalar V k (14 + 2*n)) = scalar V k (14 + 2*n+1) := by
  interval_cases n
  · exact ⟨pos (I_box (V := V) hk) (by decide), rfl⟩
  · exact ⟨pos (T_box (V := V) hk) (by decide), rfl⟩
  · exact ⟨pos (W_box (V := V) hk) (by decide), rfl⟩
  · exact ⟨pos (B_box (V := V) hk) (by decide), rfl⟩
  · exact ⟨pos (C_box (V := V) hk) (by decide), rfl⟩
  · exact ⟨pos (D_box (V := V) hk) (by decide), rfl⟩
  · exact ⟨pos (U6_box (V := V) hk) (by decide), rfl⟩
  · exact ⟨pos (U7_box (V := V) hk) (by decide), rfl⟩
  · exact ⟨pos (U8_box (V := V) hk) (by decide), rfl⟩
  · exact ⟨pos (U9_box (V := V) hk) (by decide), rfl⟩
  · exact ⟨pos (O_box (V := V) hk) (by decide), rfl⟩

set_option maxHeartbeats 1400000 in
theorem schedule_ok (mh : MinProfile (Binary.s V) h x)
    (hk : k ∈ Set.Icc (0.096354:ℝ) 0.25) (l : Ledger.Line) :
    (schedule l).cost h x (rightBound (capacity C3)) (prices V k) ≤ 0 := by
  have hp : 0 < vP V := by linarith [(vP_bounds V).1]
  have hm : 0 < vM V := by linarith [(vM_bounds V).1]
  unfold schedule
  dsimp only
  split
  · exact CapTree.tree_ok V mh hp _
  · exact CapTree.tree_ok V mh hm _
  · exact projected (V := V) (k := k) (good_prices mh _ _ _ _ _ _)
      (pos (H_box hk) (by decide)) rfl rfl _
  · exact signed_ok (u := M V k) (v := a V k) (good_prices mh _ _ _ _ _ _)
      (pos (M_box hk) (by decide)) rfl rfl 9 2 _ (by decide)
      (by norm_num [a,pair]; rw [show 9/2 * M V k = 9*M V k/2 by ring])
  · let n := (l.arg 1 - 13) % 11
    let i := 14 + 2*n
    obtain ⟨hu,he⟩ := ordinary (V := V) hk n (Nat.mod_lt _ (by decide))
    have atSlot (j : ℕ) (hj : j = i ∨ j = i+1) :
        prices V k j = rightBound (scalar V k j) := by
      have hn : n < 11 := Nat.mod_lt _ (by decide)
      unfold i at hj
      simp [prices,price,show ¬ j ≤ 10 by omega,show j ≠ 36 by omega,logs]
    exact signed_ok (u := scalar V k i) (v := scalar V k (i+1)) (good_prices mh _ _ _ _ _ _)
      hu (atSlot _ (.inl rfl)) (atSlot _ (.inr rfl)) 1 1 _ (by decide)
      (by norm_num; exact he)

set_option maxHeartbeats 1400000 in
theorem crown_ok (mh : MinProfile (Binary.s V) h x)
    (hk : k ∈ Set.Icc (0.096354:ℝ) 0.25) (l : Ledger.Line) :
    (Weave.crown l).cost h x (rightBound (capacity C3)) (prices V k) ≤ 0 := by
  unfold Weave.crown
  dsimp only
  split
  · exact Weave.fixed_ok (good_prices mh _ _ _ _ _ _) l rfl rfl rfl
  · exact Weave.prefix_ok (good_prices mh _ _ _ _ _ _) l
  · exact Weave.local_ok (u := M V k) (z := a V k) (good_prices mh _ _ _ _ _ _)
      (pos (M_box hk) (by decide)) rfl rfl 9 2 _ (by decide)
      (by norm_num [a,pair]; rw [show 9/2 * M V k = 9*M V k/2 by ring])
  · let n := (l.arg 1 - 13) % 11
    let i := 14 + 2*n
    obtain ⟨hu,he⟩ := ordinary (V := V) hk n (Nat.mod_lt _ (by decide))
    have atSlot (j : ℕ) (hj : j = i ∨ j = i+1) :
        prices V k j = rightBound (scalar V k j) := by
      have hn : n < 11 := Nat.mod_lt _ (by decide)
      unfold i at hj
      simp [prices,price,show ¬ j ≤ 10 by omega,show j ≠ 36 by omega,logs]
    exact Weave.local_ok (u := scalar V k i) (z := scalar V k (i+1)) (good_prices mh _ _ _ _ _ _)
      hu (atSlot _ (.inl rfl)) (atSlot _ (.inr rfl)) 1 1 _ (by decide)
      (by norm_num; exact he)

end Model
end Shannon.Web
