module

public import Petals.Search
public import Mathlib.Tactic.FinCases

/-!
# Soundness of the route check

The induction keeps a set of row indices already selected. If any
remaining row uses the first route in the menu, select such a row.
Otherwise discard that route. This avoids assuming an ordering on the
reading or on the route alphabet.
-/

@[expose] public section
namespace Shannon.Petals.Five
open Finset

variable {n : ℕ} {A B : ℕ → Bool} {L : List (Route n)}

lemma together_of_eq (w : Fin 5 → State) (h : ∀ i j, w i = w j) :
    together (∑ i, key (w i)) := by
  have e : w = fun _ => w 0 := funext fun i => h i 0
  rw [e,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  generalize w 0 = a
  fin_cases a <;> decide

namespace Search

def summary (x : Fin 5 → Route n) (I : Finset (Fin 5)) : Counts n :=
  ⟨∑ i ∈ I, key (x i).src, ∑ i ∈ I, key (x i).dst,
    fun j => Column.tally (fun i => (x i).tag j) I⟩

lemma summary_empty (x : Fin 5 → Route n) : summary x ∅ = initial n := by
  simp [summary, initial, Column.tally]

lemma summary_insert (x : Fin 5 → Route n) {i : Fin 5} {I : Finset (Fin 5)} (hi : i ∉ I) :
    summary x (insert i I) = add (summary x I) (x i) := by
  simp [summary,add,sum_insert hi,Column.tally_insert _ hi]

private lemma same_of_mem (h : same L) {a b : Route n} (ha : a ∈ L) (hb : b ∈ L) : a = b := by
  cases L with
  | nil => simp at ha
  | cons r rs =>
    have e (t : Route n) (ht : t ∈ r::rs) : t = r :=
      (List.mem_cons.mp ht).elim id fun h' =>
        of_decide_eq_true (List.all_eq_true.mp h t h')
    exact (e a ha).trans (e b hb).symm

private lemma scan_sound (x : Fin 5 → Route n)
    (ha : A (∑ i, key (x i).src))
    (hp : ∀ I : Finset (Fin 5), possible (I.card-1) (summary x I))
    (d : ℕ) (I : Finset (Fin 5)) (seen menu : List (Route n))
    (hd : I.card + d = 5) (hs : ∀ i ∈ I, x i ∈ seen) (hm : ∀ i ∉ I, x i ∈ menu)
    (hc : scan A B d (summary x I) seen menu) :
    B (∑ i, key (x i).dst) ∧ ((∀ i j, (x i).dst = (x j).dst) → ∀ i j, x i = x j) := by
  induction d generalizing I seen menu with
  | zero =>
    have e := eq_univ_of_card I (by simpa using hd)
    subst I
    simp only [scan,summary,ha,Bool.not_true,Bool.false_or,Bool.and_eq_true,
      Bool.or_eq_true,Bool.not_eq_true'] at hc
    refine ⟨hc.1,fun h i j => ?_⟩
    have ht := together_of_eq (fun i => (x i).dst) h
    exact same_of_mem (hc.2.resolve_left (by simp [ht])) (hs i (mem_univ _)) (hs j (mem_univ _))
  | succ d ih =>
    rw [scan] at hc
    induction menu with
    | nil =>
      have e : I = univ := eq_univ_of_forall fun i => by
        by_contra h
        simpa using hm i h
      rw [e,card_univ,Fintype.card_fin] at hd
      omega
    | cons r rs tail =>
      rw [each, Bool.and_eq_true] at hc
      by_cases h : ∃ i ∉ I, x i = r
      · obtain ⟨i,hi,rfl⟩ := h
        have hcard := card_insert_of_notMem hi
        have hfit := hp (insert i I)
        rw [show (insert i I).card - 1 = 4-d by omega, summary_insert x hi] at hfit
        apply ih (insert i I) (x i :: seen) (x i :: rs) (by omega)
        · intro j hj
          rcases mem_insert.mp hj with e|h'
          · simp [e]
          · exact List.mem_cons_of_mem _ (hs j h')
        · exact fun j hj => hm j (fun h' => hj (mem_insert_of_mem h'))
        · rw [summary_insert x hi]
          simpa only [hfit,Bool.not_true,Bool.false_or] using hc.1
      · apply tail _ hc.2
        intro i hi
        exact (List.mem_cons.mp (hm i hi)).resolve_left fun e => h ⟨i,hi,e⟩

theorem sound (hc : check A B L) (x : Fin 5 → Route n) (hx : ∀ i, x i ∈ L)
    (z : Fin 5 → Fin n → Mask 9) (hz : ∀ i j, z i j ∈ ((x i).tag j).masks)
    (hw : ∀ j, Mask.Weak fun i => z i j)
    (ha : A (∑ i, key (x i).src)) :
    B (∑ i, key (x i).dst) ∧ ((∀ i j, (x i).dst = (x j).dst) → ∀ i j, x i = x j) := by
  apply scan_sound x ha _ 5 ∅ [] L (by simp) (by simp) (fun i _ => hx i)
  · rw [summary_empty]
    exact hc
  · intro I
    apply List.all_eq_true.mpr
    intro c h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact Column.fits_tally (x := fun i => (x i).tag j) (fun i => hz i j) (hw j) I

end Search
end Shannon.Petals.Five
