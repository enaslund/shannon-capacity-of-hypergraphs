module

public import F7.Free

/-!
# Groups of six free copies

An ambient product carries a family of subsets indexed by a budget.
Safety at D means that a zero sum in three such subsets requires
total budget at least D. The last copy supplies 7 units and each of
the first five supplies 8 more.
-/

@[expose] public section
namespace Shannon.Seven
open E Market

/-- A family of choices in an ambient product stable under nonzero scaling. -/
structure Family (M : Market) where
  A : Type
  [site : Site A]
  [signed : Signed A]
  [limited : Limited M A]
  space : Set A
  stable : ∀ c : F, c ≠ 0 → ∀ x ∈ space, dil c x ∈ space
  part : ℕ → Set A
  sub : ∀ h, part h ⊆ space

attribute [instance] Family.site Family.signed Family.limited

variable {M : Market}

def Family.Safe (P : Family M) (D : ℕ) : Prop :=
  ∀ {i j k : ℕ} {x y z : P.A}, x ∈ P.part i → y ∈ P.part j → z ∈ P.part k →
    ZeroSum x y z → D ≤ i + j + k

lemma free_stable (c : F) (_ : c ≠ 0) (w : Word) (h : w ∈ state 8) : dil c w ∈ state 8 := by
  have hs : 4 ≤ (dil c w).length := by rw [dil_size]; exact h.2
  exact ⟨.free (by omega), hs⟩

def sixth (h : ℕ) :=
  if h < 1 then 13 else if h < 2 then 4 else if h < 3 then 5
  else if h < 4 then 11 else if h < 7 then 7 else 8

def lastPay (h : ℕ) :=
  if h = 0 then var 0 * digits 1 + var 1 * digits 1 else var (sixth h)

def lastFamily (M : Market) : Family M where
  A := Word
  space := state 8
  stable := free_stable
  part h := state (sixth h)
  sub _ := state_free

lemma last_safe (M : Market) : (lastFamily M).Safe 7 := by
  have test : (List.range 7).all fun i => (List.range 7).all fun j => (List.range 7).all
      fun k => decide (7 ≤ i+j+k) || Q (sixth i) (sixth j) (sixth k) := by decide +kernel
  intro i j k x y z hx hy hz e
  by_contra! hn
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp test
    i (List.mem_range.mpr (by omega))) j (List.mem_range.mpr (by omega)))
    k (List.mem_range.mpr (by omega))
  exact Q.exclude ((Bool.or_eq_true _ _).mp h |>.resolve_left (by simp [hn])) hx.1 hy.1 hz.1 e

lemma last_price (M : Market) (X : ℕ → ℝ) (h : ℕ) :
    (lastPay h).eval (prices M X) ≤ M.price (state (sixth h)) := by
  by_cases hh : h = 0
  swap
  · have hb : sixth h < 12 := by unfold sixth; split_ifs <;> omega
    rw [lastPay, ite_eq_right hh, eval_var, price_state hb]
  subst h
  let a : Atom := ⟨[6],1,0⟩
  let b : Atom := ⟨[0],1,1⟩
  have bad {u v w : Atom} (hu : u.p ≠ []) (hv : v.p ≠ []) (hw : w.p ≠ [])
      (ht : ¬ P73 (u.p.headD 0) (v.p.headD 0) (w.p.headD 0)) :
      ∀ x ∈ u.cell, ∀ y ∈ v.cell, ∀ z ∈ w.cell, ¬ ap x y z := by
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ _ ⟨z, _, rfl⟩ p
    apply ht
    unfold Atom.put at p
    cases eu : u.p <;> cases ev : v.p <;> cases ew : w.p <;>
      simp [eu, ev, ew, ap_cons] at hu hv hw p ⊢
    exact p.1
  change prices M X 0 * δ ^ 1 + prices M X 1 * δ ^ 1 ≤ M.price (state 13)
  rw [price_state (by decide : 0 < 12), price_state (by decide : 1 < 12)]
  refine (add_le_add (Atom.lower M (t := a) (by decide) _)
    (Atom.lower M (t := b) (by decide) _)).trans ?_
  apply M.pair (s := a.cell) (t := b.cell) (Atom.inside (by decide)) (Atom.inside (by decide))
  all_goals apply bad <;> first | decide | unfold P73; decide

/-- Prepend a scored free pair to any remaining group. -/
def affordable (h : ℕ) := freeIds.filter fun i => decide (score i ≤ h)

def memberPart (P : Family M) (h i : ℕ) : Set (Word × P.A) :=
  (pairTerm false i).cell ×ˢ P.part (h - score i)

def member (P : Family M) : Family M where
  A := Word × P.A
  space := state 8 ×ˢ P.space
  stable c hc x hx := ⟨free_stable c hc _ hx.1, P.stable c hc _ hx.2⟩
  part h := {x | ∃ i ∈ affordable h, x ∈ memberPart P h i}
  sub _ _ := by
    rintro ⟨i, _, hx⟩
    exact ⟨pair_free _ _ hx.1, P.sub _ hx.2⟩

lemma member_safe {P : Family M} {D : ℕ} (hp : P.Safe D) : (member P).Safe (8 + D) := by
  rintro h k l x y z ⟨i, hi, hx⟩ ⟨j, hj, hy⟩ ⟨m, hm, hz⟩ e
  simp only [affordable, List.mem_filter, decide_eq_true_eq] at hi hj hm
  have ha := score_bound hi.1 hj.1 hm.1 hx.1 hy.1 hz.1 e.1
  have hb := hp hx.2 hy.2 hz.2 e.2
  omega

/-- Share the 21 relevant budgets at every level of the recursion. -/
def tabulate (f : ℕ → E) (h : ℕ) := ((List.range 21).map f)[h]?.getD (f h)

lemma tabulate_eq (f : ℕ → E) (h : ℕ) : tabulate f h = f h := by
  by_cases hh : h < 21
  · simp [tabulate, List.getElem?_range hh]
  · simp [tabulate, List.getElem?_eq_none (l := List.range 21) (i := h) (by simpa using hh)]

def groupPay : ℕ → ℕ → E
  | 0 => lastPay
  | n+1 => tabulate fun h => total (affordable h) fun i => groupPay n (h - score i) * freePay i

def group (M : Market) : ℕ → Family M
  | 0 => lastFamily M
  | n+1 => member (group M n)

lemma group_safe (M : Market) (n : ℕ) : (group M n).Safe (8*n + 7) := by
  induction n with
  | zero => exact last_safe M
  | succ n ih =>
    rw [show 8*(n+1)+7 = 8+(8*n+7) by omega]
    exact member_safe ih

lemma group_space (M : Market) (n : ℕ) :
    M.price (group M n).space = M.price (state 8) ^ (n+1) := by
  induction n with
  | zero => exact (pow_one _).symm
  | succ n ih =>
    change M.price (state 8 ×ˢ (group M n).space) = _
    rw [M.product, ih, pow_succ' _ (n+1)]

lemma group_price (M : Market) (X : ℕ → ℝ) (n h : ℕ) :
    (groupPay n h).eval (prices M X) ≤ M.price ((group M n).part h) := by
  induction n generalizing h with
  | zero => exact last_price M X h
  | succ n ih =>
    rw [groupPay, tabulate_eq, eval_total]
    refine M.ordered id (memberPart (group M n) h) (List.nodup_range.filter _)
      (fun i hi _ hx => ⟨i, hi, hx⟩) ?_ ?_
    · intro i hi
      have hi' := (List.mem_filter.mp hi).1
      have hp : 0 ≤ (freePay i).eval (prices M X) := by
        rw [freePay, eval_mul, eval_var, price_state (free_props hi').2.1, eval_digits]
        exact mul_nonneg (M.nonneg _) (pow_pos δ_pos _).le
      erw [memberPart, M.product, mul_comm (M.price _), eval_mul]
      exact mul_le_mul (ih _) (pair_pay _ _ _ hi') hp (M.nonneg _)
    · intro i hi j hj k hk h1 h2 x hx y hy z hz p
      exact free_agree (List.mem_filter.mp hi).1 (List.mem_filter.mp hj).1
        (List.mem_filter.mp hk).1 h1 h2 hx.1 hy.1 hz.1 p.1

end Shannon.Seven
