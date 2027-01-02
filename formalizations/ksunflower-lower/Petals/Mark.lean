module

public import Petals.Corner

/-!
# Marks on groups of four positions

An unmarked group has four regular positions. A mark prescribes the
mask at its source and puts a singleton identifying the source at its
target. The other two positions remain regular.
-/

@[expose] public section
namespace Shannon.Petals.Four
open Finset Mask

abbrev Status := Option (Fin 4 × Fin 3 × Pair)

def label (a : Fin 4) : Fin 10 := a.castLE (by decide)

def fixed : Status → Fin 4 → Option (Mask 10)
  | none, _ => none
  | some (a,t,u), p =>
    if p = a then some (corner t u) else if p = a.succAbove t then some {label a} else none

def Allows (s : Status) (p : Fin 4) (z : Mask 10) : Prop :=
  match fixed s p with
  | none => z.card = 2 ∨ z.card = 5
  | some w => z = w

variable {a p : Fin 4} {t : Fin 3} {u : Pair} {z : Mask 10} {s : Status}

lemma Allows.source (h : Allows (some (a,t,u)) a z) : z = corner t u := by
  simpa [Allows, fixed] using h

lemma Allows.target (h : Allows (some (a,t,u)) (a.succAbove t) z) : z = {label a} := by
  simpa [Allows, fixed,Fin.succAbove_ne] using h

private lemma classify (h : Allows s p z) :
    (z.card = 2 ∨ z.card = 5) ∨
    (∃ a t u, s = some (a,t,u) ∧ p = a.succAbove t ∧ z = {label a}) ∨
    ∃ t u, s = some (p,t,u) ∧ z = corner t u := by
  rcases s with _|⟨a,t,u⟩
  · exact .inl h
  by_cases ha : p = a
  · subst p
    exact .inr (.inr ⟨t,u,rfl,h.source⟩)
  by_cases hb : p = a.succAbove t
  · subst p
    exact .inr (.inl ⟨a,t,u,rfl,rfl,h.target⟩)
  · exact .inl (by simpa [Allows,fixed,ha,hb] using h)

lemma Allows.pos (h : Allows s p z) : 0 < z.card := by
  rcases classify h with h|⟨a,t,u,_,_,rfl⟩|⟨t,u,_,rfl⟩
  · omega
  · simp
  · simp

private lemma high (h : Allows s p z) (hc : 5 < z.card) :
    ∃ t u, s = some (p,t,u) ∧ z = corner t u := by
  rcases classify h with h|⟨a,t,u,_,_,rfl⟩|e
  · omega
  · simp at hc
  · exact e

private lemma decode (h : Allows s (a.succAbove t) {label a}) :
    ∃ u, s = some (a,t,u) := by
  rcases classify h with h|⟨b,v,w,e,h₁,h₂⟩|⟨v,w,_,h₁⟩
  · simp at h
  · have hab : a = b := Fin.castLE_injective (by decide : 4 ≤ 10)
      (singleton_inj.mp h₂)
    subst b
    have : t = v := Fin.succAbove_right_injective h₁
    exact ⟨w,by rw [this,e]⟩
  · have h' := congrArg card h₁
    simp at h'

/-- Weak groups agree on the entire mark, including the two omissions. -/
theorem status_code (S : Fin 4 → Status) (Z : Fin 4 → Fin 4 → Mask 10)
    (hz : ∀ i p, Allows (S i) p (Z i p)) (hw : ∀ p, Mask.Weak fun i => Z i p) :
    ∀ i l, S i = S l := by
  by_cases h : ∀ i, S i = none
  · exact fun i l => (h i).trans (h l).symm
  push Not at h
  obtain ⟨d,hd⟩ := h
  obtain ⟨⟨a,t₀,u₀⟩,hd⟩ := Option.ne_none_iff_exists'.mp hd
  let H := univ.filter fun i => 5 < (Z i a).card
  have hne : H.Nonempty := by
    have h := hz d a
    rw [hd] at h
    exact ⟨d,mem_filter.mpr ⟨mem_univ _,by simp [h.source]⟩⟩
  choose! t u hs he using fun i (hi : i ∈ H) => high (hz i a) (mem_filter.mp hi).2
  obtain ⟨b,hb,c,hc,hbc,et⟩ := repeated_type (hw a) H hne t u he fun i hi =>
    le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  let p := a.succAbove (t b)
  have hb' : Z b p = {label a} := Allows.target (by rw [← hs b hb]; exact hz b _)
  have hc' : Z c p = {label a} := Allows.target (t := t b) (by
    unfold p; rw [et, ← hs c hc]; exact hz c _)
  have hu : sites (fun i => Z i p) = {label a} :=
    ((hw p).repeat_eq hbc (hb'.trans hc'.symm)).symm.trans hb'
  have hsing (i) : Z i p = {label a} := by
    apply eq_of_subset_of_card_le
    · rw [← hu]; exact Mask.sub (fun j => Z j p) i
    · rw [card_singleton]; exact (hz i p).pos
  choose v hv using fun i => decode (a := a) (t := t b)
    (show Allows (S i) p {label a} by rw [← hsing i]; exact hz i p)
  have hsrc (i) : Z i a = corner (t b) (v i) := Allows.source (by rw [← hv i]; exact hz i _)
  have hh : Mask.Weak fun i => corner (t b) (v i) := by
    simp_rw [← hsrc]
    exact hw a
  intro i l
  rw [hv i,hv l,corner_code hh i l]

end Shannon.Petals.Four
