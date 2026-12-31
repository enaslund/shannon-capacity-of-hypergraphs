module

public import Shannon.ChainWords

@[expose] public section

/-!
# Grouping the retained words

Append common ones so that even rank zero admits the row tests. Group
a selected binary word with the higher of its two possible neighboring
ranks. The lower neighbor cannot give a retained pair.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r : ℕ} {g : ℝ}


variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y z : Word ι}

open scoped Fin.CommRing

abbrev Axes (ι : Type) (j : ℕ) := ι ⊕ Fin (j+3)
abbrev Ambient (ι : Type) (j : ℕ) := Axes ι j → F

def pad (j : ℕ) (x : Word ι) : Word (Axes ι j) := Sum.elim x (fun _ => 1)
def chart (j : ℕ) (x : Word ι) := flag (pad j x)

omit [DecidableEq ι] in
lemma pad_rank (j : ℕ) (x : Word ι) : (ones (pad j x)).card = j+3+(ones x).card := by
  simp only [ones,Finset.card_filter,Fintype.sum_sum_type,pad]
  simp [add_comm]

lemma chart_rank (j : ℕ) (x : Word ι) :
    Module.finrank F (chart j x).1 = j+3+(ones x).card :=
  (coordinate_rank _).trans (pad_rank j x)

omit [Fintype ι] [DecidableEq ι] in
lemma pad_single (j : ℕ) (h : single x) : single (pad j x) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨Sum.inl i,by intro a; cases a <;> simp [pad,hi]⟩

omit [Fintype ι] [DecidableEq ι] in
lemma pad_line (j : ℕ) (e : (words ι).H x y z) :
    (words (Axes ι j)).H (pad j x) (pad j y) (pad j z) := by
  rintro (i|i)
  · exact e i
  · exact C3_diag _

lemma pair (j : ℕ) (hx : binary x) (hy : single y) (hz : single z)
    (e : (words ι).H x y z) (he : res y = res z) :
    ((ones y).card+2 = (ones x).card ∧ (ones z).card+2 = (ones x).card ∧
        Below (chart j x) (chart j y) (chart j z)) ∨
    ((ones y).card = (ones x).card+1 ∧ (ones z).card = (ones x).card+1 ∧
        HighPair (chart j x) (chart j y) (chart j z)) := by
  have f : binary (pad j x) := by
    rintro (i|i)
    · exact hx i
    · exact (by decide : (1 : Fin 3) ≠ 2)
  have k : res (pad j y) = res (pad j z) := by
    unfold res at *
    simp only [pad,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,he]
  have r' := neighbors f (pad_single j hy) (pad_single j hz) (pad_line j e) k
  simp only [pad_rank] at r'
  rcases r' with ⟨p,q,v⟩|⟨p,q,v⟩
  · exact .inl ⟨by omega,by omega,v⟩
  · exact .inr ⟨by omega,by omega,v⟩

def flags (a : Fin 3) (r : ℕ) : Finset (Word ι) := (byRes single a).filter
  fun x => (ones x).card = r

def marks (a : Fin 3) (r : ℕ) : Finset (Word ι) := (byRes binary a).filter
  fun x => (ones x).card+1 = r

variable {a : Fin 3}

lemma in_flags : x ∈ flags a r ↔ single x ∧ res x = a ∧ (ones x).card = r := by
  simp [flags,byRes,and_assoc]

lemma in_marks : x ∈ marks a r ↔ binary x ∧ res x = a ∧ (ones x).card+1 = r := by
  simp [marks,byRes,and_assoc]

omit [Fintype ι] [DecidableEq ι] in
lemma diagonal (e : (words ι).H x y y) : x = y :=
  funext fun i => (show ∀ u v : Fin 3, C3 u v v → u=v by unfold C3; decide) _ _ (e i)

lemma system (ι : Type) [Fintype ι] [DecidableEq ι] (j r : ℕ) (a : Fin 3) :
    System (j+2+r+1) (words ι) (chart j) (flags a r) := by
  have rank {x : Word ι} (h : x ∈ flags a r) : (ones (pad j x)).card = j+2+r+1 := by
    rw [pad_rank,(in_flags.mp h).2.2]; omega
  constructor
  · intro x hx
    obtain ⟨i,hi⟩ := pad_single j (in_flags.mp hx).1
    rw [chart,flag_eq hi]
    exact dims hi (rank hx)
  intro x y z hx hy hz e
  by_cases eq : x=y
  · subst y; exact .inl ⟨rfl,(diagonal (rot (rot e))).symm⟩
  right
  obtain ⟨i,hi⟩ := pad_single j (in_flags.mp hx).1
  obtain ⟨k,hk⟩ := pad_single j (in_flags.mp hy).1
  obtain ⟨l,hl⟩ := pad_single j (in_flags.mp hz).1
  unfold chart
  rw [flag_eq hi,flag_eq hk,flag_eq hl]
  exact edge hi hk hl (pad_line j e) (fun p => eq (funext fun a => congrFun p (Sum.inl a)))
    ((rank hx).trans (rank hy).symm) ((rank hy).trans (rank hz).symm)

omit [Fintype ι] [DecidableEq ι] in
lemma binary_diag (hx : binary x) (hy : binary y) (hz : binary z)
    (e : (words ι).H x y z) : x=y ∧ y=z :=
  ⟨funext fun t => no_two _ _ _ (e t) (hx t) (hy t) (hz t),
    funext fun t => no_two _ _ _ (rot e t) (hy t) (hz t) (hx t)⟩
local instance (priority := high) choiceEq : DecidableEq (Word ι) := Classical.typeDecidableEq _


lemma above (ι : Type) [Fintype ι] [DecidableEq ι] (j r : ℕ) (a : Fin 3) :
    Above (j+2+r) (words ι) (chart j) (flags a r) (marks a r) := by
  refine ⟨system _ _ _ _,?_,?_,?_⟩
  · intro x hx mx
    obtain ⟨i,hi⟩ := (in_flags.mp hx).1
    exact (in_marks.mp mx).1 _ ((hi i).mpr rfl)
  · intro x hx
    rw [chart_rank,← (in_marks.mp hx).2.2]; omega
  intro x y z hx hy hz e
  have line : (words ι).H x y z :=
    e.elim id (fun h => h.elim (fun g => rot (rot g)) rot)
  obtain ⟨bx,rx,hx⟩ := in_marks.mp hx
  rcases Finset.mem_union.mp hy with hy|hy <;> rcases Finset.mem_union.mp hz with hz|hz
  · obtain ⟨sy,ry,hy'⟩ := in_flags.mp hy
    obtain ⟨sz,rz,_⟩ := in_flags.mp hz
    rcases pair j bx sy sz line (ry.trans rz.symm) with ⟨p,_⟩|⟨_,_,p⟩
    · omega
    exact .inr ⟨hy,hz,p.left,p.right,p.eq⟩
  · obtain ⟨bz,rz,_⟩ := in_marks.mp hz
    exact (no_mixed bz bx (in_flags.mp hy).1 (rot (rot line)) (rz.trans rx.symm)).elim
  · obtain ⟨by',ry,_⟩ := in_marks.mp hy
    exact (no_mixed bx by' (in_flags.mp hz).1 line (rx.trans ry.symm)).elim
  · exact .inl (binary_diag bx (in_marks.mp hy).1 (in_marks.mp hz).1 line)

end Shannon.Layer.Active.Chain
