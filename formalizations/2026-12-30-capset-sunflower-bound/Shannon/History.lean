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

namespace Shannon.History

/-- The same reference can retrieve a family and its price from two
separately computed histories. -/
inductive Linked {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Linked R [] []
  | cons {a b l r} : R a b → Linked R l r → Linked R (a::l) (b::r)

variable {α β : Type} {R S : α → β → Prop} {l : List α} {r : List β}

lemma Linked.map (h : Linked R l r) (e : ∀ a b, R a b → S a b) : Linked S l r := by
  induction h with
  | nil => exact .nil
  | cons p _ ih => exact .cons (e _ _ p) ih

lemma Linked.atIndex (h : Linked R l r) {a b} (k : R a b) (i : ℕ) :
    R (l[i]?.getD a) (r[i]?.getD b) := by
  induction h generalizing i with
  | nil => exact k
  | cons p _ ih =>
    cases i
    · exact p
    · exact ih _

structure Paired (R : α → β → Prop) (d : History α) (v : History β) : Prop where
  blank : R d.blank v.blank
  rows : Linked R d.rows v.rows
  pages : Linked (Linked R) d.pages v.pages
  index : d.offset = v.offset

namespace Paired
variable {d : History α} {v : History β} {a : α} {b : β}

lemma nil (p : R a b) : Paired R (History.nil a) (History.nil b) :=
  ⟨p,.nil,.nil,rfl⟩

lemma map (h : Paired R d v) (e : ∀ a b, R a b → S a b) : Paired S d v :=
  ⟨e _ _ h.blank,h.rows.map e,h.pages.map (fun _ _ z => z.map e),h.index⟩

lemma push (h : Paired R d v) (p : R a b) : Paired R (d.push a) (v.push b) := by
  simp only [History.push,h.index]
  split
  · exact ⟨h.blank,.cons p h.rows,.cons (.cons p h.rows) h.pages,rfl⟩
  · exact ⟨h.blank,.cons p h.rows,h.pages,rfl⟩

lemma get (h : Paired R d v) (i : ℕ) : R (d.get i) (v.get i) := by
  simp only [History.get,h.index]
  split
  · exact h.rows.atIndex h.blank _
  · exact (h.pages.atIndex .nil _).atIndex h.blank _

end Paired
end Shannon.History
