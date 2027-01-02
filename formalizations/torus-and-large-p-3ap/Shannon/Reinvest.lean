module

public import Shannon.ReserveRate

@[expose] public section

/-!
# Iterating the reserve tests

A new ledger can be used if each of its tail masses is affordable
at the corresponding input of the preceding one. No comparison
of the families used at different depths is needed.
-/

namespace Shannon.Row.Plane
open Alphabet
namespace Ledger

def bare : Ledger := ⟨0,1000000000⟩

def atFee (T : Ledger) (i : ℕ) :=
  (if T.n == 0 then 2403574000 else 2263542000) - 1511361*i

def feeCut (T : Ledger) (b : Bool) (i : ℕ) :=
  if b then 100000000 else
  min 100000000 ((if T.n == 0 then 1309574000 else 1379590000) - 1511361*i)

def fixedFee (b : Bool) : ℕ := if b then 1000000000 else 0

def linked (T U : Ledger) (p b : Bool) :=
  U.n == 1000 && U.check && scan (fun j =>
    T.accept p b (T.atFee (j+1)) (T.feeCut b (j+1)) (fixedFee b+U.w (j+1))) 1000

/-- Candidate generation. Each field is checked independently. -/
def next (T : Ledger) (p b : Bool) (i : ℕ) :=
  if i == 0 then 1000000000 else T.give p b (T.atFee i) (T.feeCut b i) - fixedFee b

def assemble (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, bits => bits
  | i+1, w, a, b, bits =>
    let u := f i
    let v := a+w
    let r := b+2*a+w
    assemble f i u v r ((bits <<< 128) + (r <<< 70) + (v <<< 30) + u)

def bank (T : Ledger) (p b : Bool) := assemble (T.next p b) 1001 0 0 0 0

variable {T U : Ledger} {p b : Bool} {i : ℕ}
  [regime : Policy] {V : Prices} {H : Family}

omit regime in
lemma fee_point (T : Ledger) (hi : i ≤ 1000) :
    point (T.atFee i) = T.origin (argument i) := by
  unfold atFee point origin argument param
  simp only [beq_iff_eq]
  split <;> rw [Nat.cast_sub (by omega)] <;> push_cast <;> ring

omit regime in
lemma fee_floor (T : Ledger) (b i) :
    max 0 (T.floor b (argument i)) ≤ point (T.feeCut b i) := by
  unfold floor upper feeCut point argument param
  simp only [beq_iff_eq]
  split
  · norm_num
  have hn (u v : ℕ) : (u:ℝ)-v ≤ ↑(u-v) := by
    rw [sub_le_iff_le_add,← Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)
  split <;> rw [Nat.cast_min,← min_div_div_right (by norm_num : (0:ℝ) ≤ 1000000000)]
  all_goals
    apply le_min
    · exact max_le (by norm_num) (min_le_of_left_le (by norm_num))
    refine max_le (by positivity) (min_le_of_right_le ?_)
    apply le_trans _ (div_le_div_of_nonneg_right (hn _ _) (by norm_num))
    push_cast; linarith

omit regime in
lemma linked_check (h : T.linked U p b = true) : U.Valid ∧ U.n = 1000 := by
  simp only [linked,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨valid h.1.2,h.1.1⟩

lemma Funded.step (F : Funded V T p b H) (hv : Available V p) (hm : Monotone H)
    (h : T.Valid) (hu : T.linked U p b = true) :
    Funded V U p b (reinforced.tests H) := by
  obtain ⟨ha,hb⟩ := linked_check hu
  rw [show reinforced = U.plan by simp [plan,hb]]
  apply ha.funded (.inr hb) hv hm
  rintro (_|j) hj hj'
  · contradiction
  simp only [linked,Bool.and_eq_true,scan_iff] at hu
  have he := F.at_point h (x := argument (j+1)) (by
    have hl : ((j+1:ℕ):ℝ) ≤ 1000 := by exact_mod_cast hj.trans_eq hb
    unfold argument param; linarith only [hl])
    (T.fee_point (hj.trans_eq hb)) (T.fee_floor b _) (hu.2 j (by omega))
  rw [show overlap b + U.W (j+1) = point (fixedFee b+U.w (j+1)) by
    cases b <;> simp [W,point,fixedFee,overlap]; ring]
  exact he

omit regime in
lemma bare_valid : bare.Valid := valid (by decide +kernel)

def initialFamily : Family := fun _ => ∅

lemma seeded (hv : Available V p) (b) : Funded V bare p b (base.tests initialFamily) := by
  change Funded V bare p b (bare.plan.tests _)
  exact bare_valid.funded (.inl rfl) hv (fun _ _ _ => le_rfl)
    (fun _ h h' => (h' (Nat.eq_zero_of_le_zero h)).elim)

end Ledger

noncomputable def backing := reinforced.tests (reinforced.tests (base.tests Ledger.initialFamily))

lemma backing_mono : Monotone backing := Reserve.grows _ _

lemma backing_safe : Safe backing :=
  Reserve.safe _ (Reserve.safe _ (Reserve.safe _ (fun _ _ _ _ _ _ hx => False.elim hx)))

lemma backing_funded [regime : Policy] {p b : Bool} {V : Prices} {T U : Ledger}
    (hv : Ledger.Available V p) (h : Ledger.bare.linked T p b = true)
    (g : T.linked U p b = true) : Ledger.Funded V U p b backing :=
  ((Ledger.seeded hv b).step hv (Reserve.grows _ _) Ledger.bare_valid h).step hv
    (Reserve.grows _ _) (Ledger.linked_check h).1 g

end Shannon.Row.Plane
