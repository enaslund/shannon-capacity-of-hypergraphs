module

public import F5Lines.Parity

/-!
# Selecting positions of one color

Read the ordinary word from right to left. When a nonblank is added at
the front it can be marked. The next nonblank can also be marked if it
is the same sign and is the unique copy of that sign in the tail.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines.Mark
open Finset

abbrev Letter := Fin 3
abbrev Chunk (t : ℕ) := Fin t → Letter

def base : Letter → F := ![0, 1, 4]
def extra : Letter → F := ![0, 3, 2]

theorem base_inj : Function.Injective base := by
  intro i j
  exact (show ∀ i j, base i = base j → i = j by decide) i j

/-- The statistics needed when extending a word by one position. -/
structure Stats where
  count : Letter → ℕ
  first : Letter
  num : ℕ
  r : ℕ

def start : Stats := ⟨fun _ => 0, 0, 0, 0⟩

def put (d : Letter) (s : Stats) : Stats :=
  if d = 0 then s else
  ⟨fun k => (if k = d then 1 else 0) + s.count k, d,
    if s.first = d ∧ s.count d = 1 then 2 else 1,
    (if d = 1 then 1 else 4) + s.r⟩

def stats : {t : ℕ} → Chunk t → Stats
  | 0, _ => start
  | _+1, w => put (w 0) (stats (Fin.tail w))

variable {t : ℕ}

theorem num_le (w : Chunk t) : (stats w).num ≤ 2 := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [stats, put]
    split
    · exact ih _
    · simp only; split <;> decide

theorem count_eq (w : Chunk t) (d : Letter) (hd : d ≠ 0) :
    (stats w).count d = #{i | d = w i} := by
  induction t with
  | zero => simp [stats, start]
  | succ t ih =>
    rw [stats, put, card_filter, Fin.sum_univ_succ]
    by_cases h : w 0 = 0
    · simp [h, hd, ih, Fin.tail, -sum_boole]
      exact card_filter _ _
    · simp [h, ih, Fin.tail, -sum_boole]
      exact card_filter _ _

theorem rank_eq (w : Chunk t) : (stats w).r = ∑ i, (base (w i)).val := by
  induction t with
  | zero => simp [stats, start]
  | succ t ih =>
    rw [stats, put, Fin.sum_univ_succ, ← show (stats (Fin.tail w)).r =
      ∑ i : Fin t, (base (w i.succ)).val from ih (Fin.tail w)]
    have hh : ∀ i, (base i).val = if i = 0 then 0 else if i = 1 then 1 else 4 := by decide
    by_cases h : w 0 = 0 <;> simp [hh, h]

theorem first_eq (w : Chunk t) (d : Letter) (hd : d ≠ 0) (h : (stats w).first = d) :
    ∃ i, w i = d ∧ ∀ j, j < i → w j = 0 := by
  induction t with
  | zero => exact (hd h.symm).elim
  | succ t ih =>
    rw [stats, put] at h
    split at h
    · rename_i hw
      obtain ⟨i, hi, hj⟩ := ih _ h
      refine ⟨i.succ, hi, fun j => ?_⟩
      cases j using Fin.cases with
      | zero => exact fun _ => hw
      | succ j => exact fun e => hj _ (Fin.succ_lt_succ_iff.mp e)
    · exact ⟨0, h, fun j e => ((Fin.zero_le _).not_gt e).elim⟩

def OK (w : Chunk t) (j : Fin t) : Prop :=
  w j ≠ 0 ∧ ∀ i, i < j → w i ≠ 0 → w i = w j ∧
    ∀ k, k ≠ i → k ≠ j → w k ≠ w j

theorem select (w : Chunk t) :
    ∃ s : Finset (Fin t), s.card = (stats w).num ∧ ∀ j ∈ s, OK w j := by
  induction t with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ t ih =>
    rw [stats, put]
    by_cases h : w 0 = 0
    · rw [ite_eq_left h]
      obtain ⟨s, hs, hj⟩ := ih (Fin.tail w)
      refine ⟨s.map (Fin.succEmb _), (card_map _).trans hs, ?_⟩
      intro j e
      obtain ⟨a, ha, rfl⟩ := mem_map.mp e
      change OK w a.succ
      refine ⟨(hj a ha).1, fun i => ?_⟩
      cases i using Fin.cases with
      | zero => exact fun _ he => (he h).elim
      | succ i =>
        intro hi he
        obtain ⟨hi, hk⟩ := (hj a ha).2 i (Fin.succ_lt_succ_iff.mp hi) he
        refine ⟨hi, fun k => ?_⟩
        cases k using Fin.cases with
        | zero => exact fun _ _ e => (hj a ha).1 (e.symm.trans h)
        | succ k => exact fun u v => hk k (mt (congrArg Fin.succ) u) (mt (congrArg Fin.succ) v)
    rw [ite_eq_right h]
    have hz : OK w 0 := ⟨h, fun i e => ((Fin.zero_le _).not_gt e).elim⟩
    simp only
    split
    · rename_i hc
      obtain ⟨j, hj, hprev⟩ := first_eq (Fin.tail w) (w 0) h hc.1
      have he := hc.2
      rw [count_eq _ _ h, card_eq_one] at he
      obtain ⟨u, hu⟩ := he
      have unique (k) (hk : (Fin.tail w) k = w 0) : k = u :=
        mem_singleton.mp (hu ▸ (mem_filter.mpr ⟨mem_univ k, hk.symm⟩ :
          k ∈ univ.filter (fun a => w 0 = Fin.tail w a)))
      refine ⟨{0, j.succ}, ?_, ?_⟩
      · rw [card_insert_of_notMem (by simp [Ne.symm j.succ_ne_zero]), card_singleton]
      simp only [mem_insert, mem_singleton]
      rintro i (rfl|rfl)
      · exact hz
      refine ⟨fun he => h (hj.symm.trans he), fun i => ?_⟩
      cases i using Fin.cases with
      | zero =>
        refine fun _ _ => ⟨hj.symm, fun k => ?_⟩
        cases k using Fin.cases with
        | zero => exact fun he => (he rfl).elim
        | succ k => exact fun _ hk e => hk (congrArg Fin.succ
            ((unique k (e.trans hj)).trans (unique j hj).symm))
      | succ i => exact fun he hn => (hn (hprev i (Fin.succ_lt_succ_iff.mp he))).elim
    · exact ⟨{0}, card_singleton _, by simpa using hz⟩

def sites (w : Chunk t) := (select w).choose

theorem sites_card (w : Chunk t) : (sites w).card = (stats w).num :=
  (select w).choose_spec.1

theorem site_ok (w : Chunk t) {j} (hj : j ∈ sites w) : OK w j :=
  (select w).choose_spec.2 _ hj

end Shannon.Lines.Mark
