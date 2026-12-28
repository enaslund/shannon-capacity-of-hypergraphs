module

public import Mathlib.Data.List.Basic

@[expose] public section

/-!
# Sharing repeated lookups in a list

Splitting off the low bits first lets different calls share the same
sublists. The result of a lookup is unchanged, including past the end.
-/

namespace Shannon.Adm.Partition

variable {α : Type}

def alternate : List α → List α × List α
  | [] => ([],[])
  | [a] => ([a],[])
  | a::b::xs => let p := alternate xs; (a::p.1,b::p.2)

lemma alternate_get (xs : List α) (j : ℕ) :
    (alternate xs).1[j]? = xs[2*j]? ∧ (alternate xs).2[j]? = xs[2*j+1]? := by
  induction j generalizing xs with
  | zero => cases xs with
    | nil => simp [alternate]
    | cons a l => cases l <;> simp [alternate]
  | succ j ih =>
    cases xs with
    | nil => simp [alternate]
    | cons a l =>
      cases l with
      | nil => simp [alternate,Nat.mul_succ]
      | cons b l => simpa [alternate,Nat.mul_succ] using ih l

def access (xs : List α) (i : ℕ) : ℕ → Option α
  | 0 => xs[i]?
  | d+1 =>
    if i%2 = 0 then access (alternate xs).1 (i/2) d else access (alternate xs).2 (i/2) d

lemma access_eq (xs : List α) (i d : ℕ) : access xs i d = xs[i]? := by
  induction d generalizing xs i with
  | zero => rfl
  | succ d ih =>
    rw [access]
    split
    · rw [ih,(alternate_get _ _).1,show 2*(i/2) = i by omega]
    · rw [ih,(alternate_get _ _).2,show 2*(i/2)+1 = i by omega]

def lookup (xs : List α) (i : ℕ) := access xs i 8

lemma lookup_eq (xs : List α) (i : ℕ) : lookup xs i = xs[i]? := access_eq _ _ _

end Shannon.Adm.Partition
