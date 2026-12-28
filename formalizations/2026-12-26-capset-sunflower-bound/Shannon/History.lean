module

public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# Sharing results in finite certificates

References count backwards from the most recent result. Saving the
tail list at each sixteenth instruction keeps long lookups cheap. To
certify a lookup it suffices to check every saved record, including
the default for out-of-range references.
-/

namespace Shannon

structure History (α : Type) where
  blank : α
  rows : List α
  pages : List (List α)
  offset : ℕ

namespace History
variable {α : Type}

def nil (x : α) : History α := ⟨x,[],[],0⟩

def push (a : History α) (x : α) : History α :=
  let next := x::a.rows
  if a.offset == 15 then ⟨a.blank,next,next::a.pages,0⟩ else ⟨a.blank,next,a.pages,a.offset+1⟩

def get (a : History α) (d : ℕ) :=
  if d < 16 then a.rows[d]?.getD a.blank else
    let k := d-a.offset
    (a.pages[k/16]?.getD [])[k%16]?.getD a.blank

def Safe (P : α → Prop) (a : History α) :=
  P a.blank ∧ (∀ x ∈ a.rows, P x) ∧ ∀ l ∈ a.pages, ∀ x ∈ l, P x

variable {P : α → Prop} {a : History α} {x : α} {l : List α}

lemma safe_nil (h : P x) : Safe P (nil x) := by simp [Safe,nil,h]

lemma Safe.push (h : Safe P a) (g : P x) : Safe P (a.push x) := by
  have hl : ∀ y ∈ x::a.rows, P y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact g
    · exact h.2.1 _ hy
  simp only [History.push]
  split
  · refine ⟨h.1,hl,?_⟩
    intro l e
    rcases List.mem_cons.mp e with rfl|e
    · exact hl
    · exact h.2.2 _ e
  · exact ⟨h.1,hl,h.2.2⟩

private lemma lookup (hx : P x) (h : ∀ y ∈ l, P y) (d : ℕ) : P (l[d]?.getD x) := by
  cases e : l[d]? with
  | none => exact hx
  | some y => exact h y (List.mem_of_getElem? e)

lemma Safe.get (h : Safe P a) (d : ℕ) : P (a.get d) := by
  simp only [History.get]
  split
  · exact lookup h.1 h.2.1 _
  apply lookup h.1
  cases e : a.pages[(d-a.offset)/16]? with
  | none => simp
  | some l => exact h.2.2 l (List.mem_of_getElem? e)

lemma Safe.run {β : Type} (h : Safe P a) (f : History α → β → α)
    (step : ∀ {u}, Safe P u → ∀ c, P (f u c)) (l : List β) :
    Safe P (l.foldl (fun u c => u.push (f u c)) a) := by
  induction l generalizing a with
  | nil => exact h
  | cons c l ih => exact ih (h.push (step h c))

end History
end Shannon
