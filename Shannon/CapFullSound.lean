module

public import Shannon.CapFullScalar
public import Shannon.CapFullComparisons
public import Shannon.CapFullLiftSound

@[expose] public section

/-!
# Soundness of all full-certificate instructions

All comparison classes are interpreted at a single valuation and a
single choice of returned fraction. This result applies to every list of rows,
independently of the encoder.
-/
noncomputable section
namespace Shannon.CapFull
open Tensor (Global)
open Target Target.Nested Ledger CapPrice

variable (V : Global cap) {k η : ℝ} {h x : ℝ → ℝ}
    (mh : MinProfile (Binary.s V) h x)
    (hk : k ∈ Set.Icc (0.0956:ℝ) 0.25) (he : η ∈ Set.Icc (0.35:ℝ) 1)
    (hi : capacity C3 ≤ 2.24222)
include mh hk he hi

private theorem lifted (z : Term) (a b c d e : ℕ)
    (eq : z.eval V ![scalar V k η a, scalar V k η b, scalar V k η c,
        scalar V k η d, scalar V k η e] = scalar V k η d) :
    CapLedger.Line.cost h x (rightBound (capacity C3)) (price V k η)
      ⟨a,b,c,d,e,expression z⟩ ≤ 0 := by
  let φ := prices h x (rightBound (capacity C3)) (price V k η a)
    (price V k η b) (price V k η c) (price V k η d) (price V k η e)
  have G : Good V h x φ := good_prices mh _ _ _ _ _ _
  let σ := ![scalar V k η a,scalar V k η b,scalar V k η c,scalar V k η d,scalar V k η e]
  have hs : ∀ i, Est φ (unit (i.val+2)) (σ i) := by
    intro j
    fin_cases j
    · exact slot (positive V hk he hi a) rfl
    · exact slot (positive V hk he hi b) rfl
    · exact slot (positive V hk he hi c) rfl
    · exact slot (positive V hk he hi d) rfl
    · exact slot (positive V hk he hi e) rfl
  have A := Term.sound G hs z
  change z.eval V σ = _ at eq
  rw [eq] at A
  exact residual_ok A rfl

set_option maxHeartbeats 800000 in
theorem lift_ok (l : Ledger.Line) :
    (CapFull.lift l).cost h x (rightBound (capacity C3)) (price V k η) ≤ 0 := by
  let r := fun j => l.arg (j+2)
  have F := lifted V mh hk he hi
  simp only [CapFull.lift]
  split
  · exact F _ 10 0 0 11 0 (Lift.height_eq V k r _ _ _ _)
  · exact F _ 10 0 0 14 0 (Lift.select_eq V k r _ _ _ _)
  · exact F _ 10 12 15 16 0 (Lift.armT_eq V k r _ _)
  · exact F _ 10 17 13 18 0 (Lift.armW_eq V k r _ _)
  · exact F _ 10 17 0 20 0 (Lift.armB_eq V k r _ _ _)
  · exact F _ 10 19 21 22 0 (Lift.armC_eq V k r _ _)
  · exact F _ 10 23 0 24 0 (Lift.armD_eq V k r _ _ _)
  · exact F _ 10 25 0 26 0 (Lift.higher_eq V k r 6 (by decide) _ _ _ _)
  · exact F _ 10 27 0 28 0 (Lift.higher_eq V k r 7 (by decide) _ _ _ _)
  · exact F _ 10 29 0 30 0 (Lift.higher_eq V k r 8 (by decide) _ _ _ _)
  · exact F _ 10 31 0 32 0 (Lift.higher_eq V k r 9 (by decide) _ _ _ _)
  · exact le_rfl

set_option maxHeartbeats 800000 in
theorem schedules_ok (l : Ledger.Line) :
    (schedules l).cost h x (rightBound (capacity C3)) (price V k η) ≤ 0 := by
  have pos := positive V hk he hi
  simp only [schedules]
  split
  · exact projected_ok (V := V) (k := k) (good_prices mh _ _ _ _ _ _) (pos 11) rfl rfl _
  · exact signed_ok (u := M V k) (v := a V k) (good_prices mh _ _ _ _ _ _)
      (pos 12) rfl rfl 9 2 _ (by decide)
      (by norm_num [a]; rw [show 9/2 * M V k = 9*M V k/2 by ring])
  · exact signed_ok (u := I V k) (v := i V k) (good_prices mh _ _ _ _ _ _)
      (pos 14) rfl rfl 1 1 _ (by decide) (by norm_num [i])
  · exact signed_ok (u := T V k) (v := t V k) (good_prices mh _ _ _ _ _ _)
      (pos 16) rfl rfl 1 1 _ (by decide) (by norm_num [t])
  · exact signed_ok (u := W V k) (v := s V k) (good_prices mh _ _ _ _ _ _)
      (pos 18) rfl rfl 1 1 _ (by decide) (by norm_num [s])
  · exact signed_ok (u := B V k) (v := b V k) (good_prices mh _ _ _ _ _ _)
      (pos 20) rfl rfl 1 1 _ (by decide) (by norm_num [b])
  · exact signed_ok (u := C V k) (v := c V k) (good_prices mh _ _ _ _ _ _)
      (pos 22) rfl rfl 1 1 _ (by decide) (by norm_num [c])
  · exact signed_ok (u := CapFull.D V k) (v := d V k) (good_prices mh _ _ _ _ _ _)
      (pos 24) rfl rfl 1 1 _ (by decide) (by norm_num [d])
  · exact signed_ok (u := U6 V k) (v := v6 V k) (good_prices mh _ _ _ _ _ _)
      (pos 26) rfl rfl 1 1 _ (by decide) (by norm_num [v6])
  · exact signed_ok (u := U7 V k) (v := v7 V k) (good_prices mh _ _ _ _ _ _)
      (pos 28) rfl rfl 1 1 _ (by decide) (by norm_num [v7])
  · exact signed_ok (u := U8 V k) (v := v8 V k) (good_prices mh _ _ _ _ _ _)
      (pos 30) rfl rfl 1 1 _ (by decide) (by norm_num [v8])
  · exact signed_ok (u := U9 V k) (v := v9 V k) (good_prices mh _ _ _ _ _ _)
      (pos 32) rfl rfl 1 1 _ (by decide) (by norm_num [v9])
  · exact lift_ok V mh hk he hi l

variable (L : CapShell.Layers V η) (hr : Rare k η h) (ht : (tailA:ℝ)*v9 V k + (tailB:ℝ) ≤ η)
include L hr ht

set_option maxHeartbeats 800000 in
theorem entry_ok (l : Ledger.Line) :
    (entry l).cost h x (rightBound (capacity C3)) (price V k η) ≤ 0 := by
  have hp : 0 < vP V := by linarith [(vP_bounds V).1]
  have hm : 0 < vM V := by linarith [(vM_bounds V).1]
  have hu : 0 < u V := by linarith [(ordinary_bounds V).1]
  have pos := positive V hk he hi
  unfold entry
  split
  · exact CapTree.tree_ok V mh hp _
  · exact CapTree.tree_ok V mh hm _
  · exact target_ok (good_prices mh _ _ _ _ _ _) rfl _
  · exact binary_ok (good_prices mh _ _ _ _ _ _) hu hp rfl rfl rfl _
  · exact binary_ok (good_prices mh _ _ _ _ _ _) hu hm rfl rfl rfl _
  · exact mix_ok (u := y V) (v := u V) rfl (pos 5) rfl rfl
      64 1 128 1 _ (by decide) (by norm_num [u_eq])
  · exact mix_ok (u := f V) (v := vP V) rfl (pos 8) rfl rfl
      64 1 1 1 _ (by decide) (by norm_num [vP])
  · exact mix_ok (u := r V) (v := E V) rfl (pos 6) rfl rfl
      48 1 48 1 _ (by decide) (by norm_num [E])
  · exact CapShell.shell_ok (η := η) mh (pos 9) L _ _ _ _ _
  · exact slope_ok (k := k) (η := η) (good_prices mh _ _ _ _ _ _) rfl rfl rfl hr
  · exact tail_ok (w := v9 V k) (η := η) rfl (pos 33) ht rfl rfl
  · exact endpoint_ok V hk he hi rfl (l.arg 2) rfl true
  · exact endpoint_ok V hk he hi rfl (l.arg 2) rfl false
  · exact schedules_ok V mh hk he hi l

theorem rows_ok (s : List Ledger.Row) (e : CapLedger.Line) (he' : e ∈ decode s) :
    e.cost h x (rightBound (capacity C3)) (price V k η) ≤ 0 := by
  rw [decode_eq] at he'
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he'
  exact CapLedger.scaled _ _ _ _ (entry_ok V mh hk he hi L hr ht (Ledger.line a)) (by positivity)

end Shannon.CapFull
