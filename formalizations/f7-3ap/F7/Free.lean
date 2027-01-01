module

public import F7.RowChecks
public import F7.Expressions

/-!
# Two uses of the free row

Subtract (5,0) for a member of a control group. For a joint change of
successors use (x,y) ↦ (1−x+y,y). Both maps reflect progressions.
The last 21 transformed pairs have a separate zero-sum exclusion.
-/

@[expose] public section
namespace Shannon.Seven
open E

theorem ordinary_holds (M : Market) (X : ℕ → ℝ) {i : ℕ} (hi : i < 12) :
    (ordinary i).Holds (prices M X) := by
  simp only [Rule.Holds, ordinary, eval_total, eval_mul, eval_var, eval_digits,
    List.map_singleton, List.prod_singleton, price_pool (show i < 15 by omega)]
  refine le_trans (le_of_eq (congrArg List.sum (List.map_congr_left ?_))) (ordinary_rule M hi)
  intro k hk
  rw [price_pool (row_properties i (List.mem_range.mpr hi) k hk).2.1]

def freeIds := labels 8
def score (i : ℕ) := scores[i]?.getD 0

def shift (joint : Bool) (x y : F) : F := if joint then 1 - x + y else x - 5

def rebase (joint : Bool) (t : Atom) : Atom :=
  let x := t.p.headD 0
  let y := t.p.tail.headD 0
  {t with p := [shift joint x y, y]}

def pairTerm (joint : Bool) (i : ℕ) := rebase joint (row 8 i)
def freePay (i : ℕ) := var (row 8 i).j * digits 2

lemma free_props {i : ℕ} (hi : i ∈ freeIds) :
    (row 8 i).c ≠ 0 ∧ (row 8 i).j < 12 ∧ (row 8 i).p.length = 2 := by
  have h : freeIds.all fun k =>
      decide ((row 8 k).c ≠ 0 ∧ (row 8 k).j < 12 ∧ (row 8 k).p.length = 2) := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ hi)

lemma pair_pay (M : Market) (X : ℕ → ℝ) (joint : Bool) {i : ℕ} (hi : i ∈ freeIds) :
    (freePay i).eval (prices M X) ≤ M.price (pairTerm joint i).cell := by
  rw [freePay, eval_mul, eval_digits, eval_var, price_state (free_props hi).2.1]
  exact Atom.lower M (t := pairTerm joint i) (free_props hi).1 _

lemma pair_free (joint : Bool) (i : ℕ) : (pairTerm joint i).cell ⊆ state 8 := by
  rintro _ ⟨w, hw, rfl⟩
  have h : 4 ≤ ((pairTerm joint i).put w).length := by
    rw [Atom.size]
    exact hw.2.trans (Nat.le_add_left _ _)
  exact ⟨.free (by omega), h⟩

lemma pair_safe {i : ℕ} (hi : i ∈ freeIds) (hg : 6 ≤ i) :
    (pairTerm true i).cell ⊆ state 12 := by
  have h : freeIds.all fun k =>
      decide (k < 6) || follows (pairTerm true k).j (pairTerm true k).c 12 1
        (pairTerm true k).p := by decide +kernel
  have t := Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp h i hi)
  exact Atom.inside (t.resolve_left (fun e => (Nat.not_lt.mpr hg) (of_decide_eq_true e)))

private lemma reflect_shift {a b c d e f : F} {u : Bool}
    (h : P73 (shift u a d) (shift u b e) (shift u c f)) (h' : P73 d e f) :
    P73 a b c := by
  unfold shift at h
  unfold P73 at *
  cases u <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · linear_combination h
  · linear_combination h' - h

private lemma unshift {a b c : Atom} {u : Bool} {x y z : Word}
    (ha : a.p.length = 2) (hb : b.p.length = 2) (hc : c.p.length = 2)
    (h : ap ((rebase u a).put x) ((rebase u b).put y) ((rebase u c).put z)) :
    ap (a.put x) (b.put y) (c.put z) := by
  obtain ⟨a₁, a₂, ea⟩ := List.length_eq_two.mp ha
  obtain ⟨b₁, b₂, eb⟩ := List.length_eq_two.mp hb
  obtain ⟨c₁, c₂, ec⟩ := List.length_eq_two.mp hc
  simp only [rebase, Atom.put, ea, eb, ec, List.headD_cons, List.tail_cons,
    List.cons_append, List.nil_append, ap_cons] at h ⊢
  exact ⟨reflect_shift h.1 h.2.1, h.2⟩

theorem free_agree {i j k : ℕ} {u : Bool} {x y z : Word}
    (hi : i ∈ freeIds) (hj : j ∈ freeIds) (hk : k ∈ freeIds) (hij : j ≤ i) (hjk : j ≤ k)
    (hx : x ∈ (pairTerm u i).cell) (hy : y ∈ (pairTerm u j).cell)
    (hz : z ∈ (pairTerm u k).cell) (p : ap x y z) : i = j ∧ j = k := by
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  obtain ⟨s, hs, rfl⟩ := hz
  have eq := unshift (free_props hi).2.2 (free_props hj).2.2 (free_props hk).2.2 p
  refine row_agree (by decide) hi hj hk hij hjk ?_ ?_ ?_ eq
  · rw [free_cell hi]; exact ⟨_, hv, rfl⟩
  · rw [free_cell hj]; exact ⟨_, hw, rfl⟩
  · rw [free_cell hk]; exact ⟨_, hs, rfl⟩

def lowTest (x y z : Atom) : Bool :=
  if x.p.headD 0 + y.p.headD 0 + z.p.headD 0 = 0 ∧
      x.p.tail.headD 0 + y.p.tail.headD 0 + z.p.tail.headD 0 = 0 then
    decide (x.c ≠ 0 ∧ x.c = y.c ∧ x.c = z.c) && Q x.j y.j z.j
  else true

set_option maxHeartbeats 4000000 in
private theorem score_test :
    freeIds.all fun i => freeIds.all fun j => freeIds.all fun k =>
      decide (8 ≤ score i + score j + score k) ||
      lowTest (pairTerm false i) (pairTerm false j) (pairTerm false k) := by
  decide +kernel

theorem score_bound {i j k : ℕ} {x y z : Word}
    (hi : i ∈ freeIds) (hj : j ∈ freeIds) (hk : k ∈ freeIds)
    (hx : x ∈ (pairTerm false i).cell) (hy : y ∈ (pairTerm false j).cell)
    (hz : z ∈ (pairTerm false k).cell) (p : ZeroSum x y z) :
    8 ≤ score i + score j + score k := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  obtain ⟨w, hw, rfl⟩ := hz
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp score_test i hi)
    j hj) k hk
  rcases (Bool.or_eq_true _ _).mp t with h | h
  · exact of_decide_eq_true h
  unfold lowTest at h
  split at h
  swap
  · next hn => exact (hn ⟨p.1, p.2.1⟩).elim
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp, he, hf⟩, hq⟩ := h
  have tail : ZeroSum (dil (pairTerm false i).c u) (dil (pairTerm false j).c v)
      (dil (pairTerm false k).c w) := p.2.2
  rw [← he, ← hf] at tail
  exact (Q.exclude hq hu.1 hv.1 hw.1 (Signed.pull hp tail)).elim

end Shannon.Seven
