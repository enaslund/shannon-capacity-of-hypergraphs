module

public import F7.Protection

/-! # Switching up to three successors -/

@[expose] public section
namespace Shannon.Seven
open E

abbrev Three (α : Type) := α × α × α
abbrev Key := Three ℕ
abbrev Layout := Three Slot

/-- The three labels, the selected positions and whether the first
position must share protection with the others. -/
structure Plan where
  labels : Key
  selected : Three Bool
  joint : Bool

def choices {α : Type} (a b c : List α) :=
  a.flatMap fun i => b.flatMap fun j => c.map fun k => (i,j,k)

lemma mem_choices {α : Type} {a b c : List α} {i j k : α} :
    (i,j,k) ∈ choices a b c ↔ i ∈ a ∧ j ∈ b ∧ k ∈ c := by
  simp [choices, and_assoc, and_left_comm, and_comm]

def input (s : Layout) := s.1.space ×ˢ s.2.1.space ×ˢ s.2.2.space

def reads (s : Slot) (i : ℕ) (x : Word) := i ∈ s.ids ∧ x ∈ s.fixed i

def Reads (s : Layout) (a : Key) (x : Three Word) :=
  reads s.1 a.1 x.1 ∧ reads s.2.1 a.2.1 x.2.1 ∧ reads s.2.2 a.2.2 x.2.2

def hits (s : Layout) (a c : Key) : Three Bool :=
  (s.1.special a.1 c.1, s.2.1.special a.2.1 c.2.1, s.2.2.special a.2.2 c.2.2)

namespace Plan

variable (p : Plan) (s : Layout)

def first : Pick := ⟨s.1,p.labels.1,p.selected.1⟩
def second : Pick := ⟨s.2.1,p.labels.2.1,p.selected.2.1⟩
def third : Pick := ⟨s.2.2,p.labels.2.2,p.selected.2.2⟩

def valid := (p.first s).valid && (p.second s).valid && (p.third s).valid

def expands := choices (s.1.actual p.labels.1) (s.2.1.actual p.labels.2.1)
  (s.2.2.actual p.labels.2.2)

def share := p.joint && (p.selected.2.1 || p.selected.2.2)

def block : Set (Three Word) :=
  let a := p.first s
  let b := p.second s
  let c := p.third s
  a.join p.share (b.safe ×ˢ c.safe) (b.join c.change c.safe c.last)

def pay : E :=
  let a := p.first s
  let b := p.second s
  let c := p.third s
  a.joinPay p.share (b.cost * c.cost) (b.joinPay c.change c.cost c.lastPay)

variable {p s}

lemma paid (hp : p.valid s) (h₁ : s.1.base = 4) (h₂ : s.2.1.base = 4) :
    Pays (p.pay s) (p.block s) := by
  simp only [valid, Bool.and_eq_true] at hp
  have hb := Slot.pays_keep (Pick.legal hp.1.2)
  have hc := Slot.pays_keep (Pick.legal hp.2)
  apply Pick.join_price hp.1.1 h₁ (hb.product hc)
    (Pick.join_price hp.1.2 h₂ hc (Pick.last_price hp.2) Pick.safe_last)
  exact fun _ h => ⟨h.1.1, Pick.safe_last h.2, .inl h.1⟩

lemma inside {x : Three Word} (hp : p.valid s) (hx : x ∈ p.block s) :
    x ∈ input s := by
  simp only [valid, Bool.and_eq_true] at hp
  exact ⟨Slot.full_inside (Pick.legal hp.1.1) hx.1,
    Slot.full_inside (Pick.legal hp.1.2) hx.2.1.1,
    Slot.full_inside (Pick.legal hp.2) (Pick.last_all hx.2.1.2.1)⟩

lemma read {x : Three Word} (hp : p.valid s) (hx : x ∈ p.block s) :
    ∃ a ∈ p.expands s, Reads s a x := by
  simp only [valid, Bool.and_eq_true] at hp
  obtain ⟨i, hi, ha⟩ := Slot.mem_full (Pick.legal hp.1.1) hx.1
  obtain ⟨j, hj, hb⟩ := Slot.mem_full (Pick.legal hp.1.2) hx.2.1.1
  obtain ⟨k, hk, hc⟩ := Slot.mem_full (Pick.legal hp.2) (Pick.last_all hx.2.1.2.1)
  exact ⟨(i,j,k), mem_choices.mpr ⟨hi,hj,hk⟩, ha, hb, hc⟩

/-- Test which combinations of exceptional midpoints can go unprotected. -/
def permits (p : Plan) (s : Layout) (f : Three Bool) : Bool :=
  let a := s.1.high p.labels.1 && f.1
  let b := s.2.1.high p.labels.2.1 && f.2.1
  let c := s.2.2.high p.labels.2.2 && f.2.2
  decide ((a → p.selected.1 ∧ (p.share → ¬ b ∧ ¬ c)) ∧
    (b → p.selected.2.1 ∧ (p.selected.2.2 → ¬ c)) ∧ (c → p.selected.2.2))

private lemma miss {s : Slot} {i k d : ℕ} {x y z : Word}
    (hx : reads s i x) (hz : reads s k z) (h : ap x y z) (hy : y ∈ s.kept d) :
    ¬ (s.high d && s.special i k) = true := by
  intro e
  obtain ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp e
  exact hy.2 ha _ _ hb _ hx.2 _ hz.2 h

theorem permitted {x y z : Three Word} {a c : Key}
    (hx : Reads s a x) (hy : y ∈ p.block s) (hz : Reads s c z) (h : ap x y z) :
    p.permits s (hits s a c) := by
  apply decide_eq_true
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    rcases hy.2.2 with hy | ⟨hs, hrest⟩
    · exact (miss hx.1 hz.1 h.1 hy ha).elim
    exact ⟨hs, fun u =>
      ⟨miss hx.2.1 hz.2.1 h.2.1 (hrest u).1, miss hx.2.2 hz.2.2 h.2.2 (hrest u).2⟩⟩
  · intro hb
    rcases hy.2.1.2.2 with hy | ⟨hs, hrest⟩
    · exact (miss hx.2.1 hz.2.1 h.2.1 hy hb).elim
    exact ⟨hs, fun u => miss hx.2.2 hz.2.2 h.2.2 (hrest u)⟩
  · intro hc
    by_contra no
    have hlast := hy.2.1.2.1
    rw [Pick.last, ite_eq_right (show ¬ (p.third s).change from no)] at hlast
    exact miss hx.2.2 hz.2.2 h.2.2 hlast hc

end Plan
end Shannon.Seven
