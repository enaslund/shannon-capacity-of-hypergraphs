module

public import F7.Slots

/-!
# Charging a protected or promoted slot

A selected slot may lose its protection. When another slot may need
that privilege, divide the transformed free row after its first six
terms. Use ordinary protection later for those six terms. The remaining
21 protect this slot, so the privilege passes to the remaining slots.
-/

@[expose] public section
namespace Shannon.Seven
open Market E

variable {α β : Type} [Site α] [Site β]

/-- A uniform lower price for a set of possible continuations. -/
def Pays (e : E) (s : Set α) : Prop := ∀ (M : Market) [Limited M α] (X : ℕ → ℝ),
  (∀ i, 0 < X i) → e.eval (prices M X) ≤ M.price s

lemma Pays.product {e f : E} {s : Set α} {t : Set β} (he : Pays e s) (hf : Pays f t)
    [∀ M : Market, Limited M α] [∀ M : Market, Limited M β] :
    Pays (e * f) (s ×ˢ t) := by
  intro M _ X hX
  rw [eval_mul, M.product]
  exact mul_le_mul (he M X hX) (hf M X hX)
    (E.nonneg (prices_pos M (fun i _ _ => hX i)) _) (M.nonneg _)

lemma Pays.prepend {e : E} {s : Set Word} {t : Atom} (hc : t.c ≠ 0) (h : Pays e s) :
    Pays (e * digits t.p.length) (t.on s) := by
  intro M _ X hX
  rw [eval_mul, eval_digits]
  exact (mul_le_mul_of_nonneg_right (h M X hX) (pow_pos δ_pos _).le).trans (Atom.lower M hc _)

lemma Pays.subset {e : E} {s t : Set α} (h : Pays e s) (st : s ⊆ t) : Pays e t :=
  fun M _ X hx => (h M X hx).trans (M.mono st)

lemma pays_state {i : ℕ} (hi : i < 12) : Pays (var i) (state i) :=
  fun _ _ _ _ => (price_state hi).le

lemma pays_cell {t : Atom} (hc : t.c ≠ 0) (hj : t.j < 12) :
    Pays (var t.j * digits t.p.length) t.cell := (pays_state hj).prepend hc

namespace Slot

def openPay (s : Slot) (d : ℕ) : E :=
  match s with
  | .front => if d = 7 then var 14 else var (frontAtom d).j * digits (frontAtom d).p.length
  | .col b =>
    if d = 5 then var (col b).index else var (columnAtom (col b).base d).j * digits 1
  | .idle => 1

def keepPay (s : Slot) (d : ℕ) : E :=
  if s.high d then var (s.base + 2) * digits s.mark.p.length else s.openPay d

variable {s : Slot} {d : ℕ}

lemma pays_open (hd : s.legal d) : Pays (s.openPay d) (s.full d) := by
  cases s with
  | idle =>
    intro M _ X _
    change 1 ≤ M.price ({[]} : Set Word)
    rw [M.singleton]; exact (pow_zero _).symm.le
  | col b =>
    by_cases eq : d = 5
    · subst d
      intro M _ X _
      cases b <;> rfl
    · have h : d < 5 := by simpa [legal, ids, returns, eq] using hd
      rw [openPay, ite_eq_right eq, full, ite_eq_right (show ¬(col b).returns d by simp [returns, eq])]
      apply pays_cell (t := columnAtom (col b).base d)
      · unfold columnAtom; split <;> simp; decide
      · cases b <;> simp [columnAtom, base] <;> split <;> omega
  | front =>
    by_cases eq : d = 7
    · subst d
      change Pays (var 14) (band (frontAtoms 7))
      rw [front_seven]
      intro M _ X _
      rfl
    · have hl : d < 8 := by
        change (decide (d ∈ List.range 8) || false) = true at hd
        simpa using hd
      have h : d < 7 := by omega
      rw [openPay, ite_eq_right eq]
      change Pays _ (band (frontAtoms d))
      rw [front_short h]
      have ht : (List.range 7).all fun i =>
          decide ((frontAtom i).c ≠ 0 ∧ (frontAtom i).j < 12) := by decide +kernel
      obtain ⟨hc, hj⟩ := of_decide_eq_true (List.all_eq_true.mp ht d (List.mem_range.mpr h))
      exact pays_cell hc hj

lemma pays_keep (hd : s.legal d) : Pays (s.keepPay d) (s.kept d) := by
  unfold keepPay
  split
  next hh =>
    have h : s.base + 2 < 12 ∧ Q s.base (s.base+2) (s.base+1) := by
      have hb : s.base = 0 ∨ s.base = 4 := by cases s <;> simp [base]; split <;> simp
      rcases hb with h|h <;> rw [h] <;> decide
    exact ((pays_state h.1).prepend (mark_nonzero s)).subset (protected_at hh h.2)
  next hh => exact (pays_open hd).subset (fun _ h => ⟨h, fun he => (hh he).elim⟩)

end Slot

/-- The label written in a slot and the request to change its successor. -/
structure Pick where
  s : Slot
  d : ℕ
  change : Bool

namespace Pick

def valid (p : Pick) := p.s.legal p.d && (!p.change || p.s.high p.d)
def all (p : Pick) := p.s.full p.d
def safe (p : Pick) := p.s.kept p.d
def cost (p : Pick) := p.s.keepPay p.d

def last (p : Pick) := if p.change then p.all else p.safe
def lastPay (p : Pick) := if p.change then p.s.openPay p.d else p.cost

variable {p : Pick}

lemma legal (hp : p.valid) : p.s.legal p.d := ((Bool.and_eq_true _ _).mp hp).1

lemma last_price (hp : p.valid) : Pays p.lastPay p.last := by
  unfold last lastPay
  split
  · exact Slot.pays_open (legal hp)
  · exact Slot.pays_keep (legal hp)

lemma last_all : p.last ⊆ p.all := by
  unfold last
  split
  · exact Set.Subset.rfl
  · exact fun _ h => h.1

lemma safe_last : p.safe ⊆ p.last := by
  unfold last
  split
  · exact fun _ h => h.1
  · exact Set.Subset.rfl

/-- When sharing, an unprotected first slot requires a fully protected remainder. -/
def join (p : Pick) (share : Bool) (A B : Set α) : Set (Word × α) :=
  {x | x.1 ∈ p.all ∧ x.2 ∈ B ∧ (x.1 ∈ p.safe ∨ (p.change ∧ (share → x.2 ∈ A)))}

def joinPay (p : Pick) (share : Bool) (a b : E) :=
  if p.change && share then
    total freeIds fun i => freePay i * digits p.s.mark.p.length * (if i < 6 then a else b)
  else p.lastPay * b

def jointTerm (p : Pick) (A B : Set α) (i : ℕ) :=
  p.s.mark.on (pairTerm true i).cell ×ˢ (if i < 6 then A else B)

lemma join_price [∀ M : Market, Limited M α]
    {share : Bool} {a b : E} {A B : Set α} (hp : p.valid) (base : p.s.base = 4)
    (ha : Pays a A) (hb : Pays b B) (inc : A ⊆ B) :
    Pays (p.joinPay share a b) (p.join share A B) := by
  unfold joinPay
  split
  next h =>
    obtain ⟨hc, hs⟩ := (Bool.and_eq_true _ _).mp h
    have ht : p.s.high p.d := by simpa [valid, hc, legal hp] using hp
    have safe : p.s.mark.on (state 12) ⊆ p.safe :=
      Slot.protected_at ht (by rw [base]; decide +kernel)
    intro M _ X hX
    rw [eval_total]
    refine M.ordered id (p.jointTerm A B) List.nodup_range ?_ ?_ ?_
    · rintro i hi ⟨x,y⟩ ⟨hx,hy⟩
      have subset (s : Set Word) (h : (pairTerm true i).cell ⊆ s) :
          x ∈ p.s.mark.on s := Set.image_mono h hx
      refine ⟨show x ∈ p.s.full p.d from (Slot.mark_high ht).symm ▸ subset _ (pair_free _ _), ?_⟩
      split at hy
      · exact ⟨inc hy, .inr ⟨hc, fun _ => hy⟩⟩
      next hl => exact ⟨hy, .inl (safe (subset _ (pair_safe hi (by omega))))⟩
    · intro i hi
      have hpay : Pays (freePay i) (pairTerm true i).cell := fun N _ Y _ => pair_pay N Y _ hi
      have tpay : Pays (if i < 6 then a else b) (if i < 6 then A else B) := by
        split <;> assumption
      exact ((hpay.prepend (Slot.mark_nonzero p.s)).product tpay) M X hX
    · rintro i hi j hj k hk h1 h2 x ⟨⟨_, hu, eu⟩, _⟩ y ⟨⟨_, hv, ev⟩, _⟩
        z ⟨⟨_, hw, ew⟩, _⟩ e
      apply free_agree hi hj hk h1 h2 hu hv hw
      apply Atom.back (Slot.mark_nonzero p.s)
      rw [eu, ev, ew]
      exact e.1
  next h =>
    refine ((last_price hp).product hb).subset ?_
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    refine ⟨last_all hx, hy, ?_⟩
    by_cases hc : p.change
    · exact .inr ⟨hc, fun hs => (h ((Bool.and_eq_true _ _).mpr ⟨hc,hs⟩)).elim⟩
    · exact .inl (by simpa only [last, ite_eq_right hc] using hx)

end Pick
end Shannon.Seven
