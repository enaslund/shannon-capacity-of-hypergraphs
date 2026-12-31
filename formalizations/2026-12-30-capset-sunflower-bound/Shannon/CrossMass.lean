module

public import Shannon.CrossPrice

@[expose] public section

/-!
# The total mass of words with two exceptional coordinates
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Cross
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false


open Twin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y z : Word ι}
attribute [local instance high] choiceEq
variable {V : Global cap} {a : Fin 3} {j k n r : ℕ}


lemma twice_cons {x : Word (Fin n)} {i : Fin 3} :
    twice (Fin.cons i x) ↔ (i=2 ∧ single x) ∨ (i≠2 ∧ twice x) := by
  constructor
  · intro h
    by_cases p : i=2
    · obtain ⟨k,e,f⟩ := h.at_tip (i := (0 : Fin (n+1))) (by simpa using p)
      obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm e)
      exact .inl ⟨p,k,fun l => by simpa using f l.succ⟩
    obtain ⟨k,l,e,f⟩ := h
    have b := not_congr (f 0)
    simp [p] at b
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm b.1)
    obtain ⟨l,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm b.2)
    exact .inr ⟨p,k,l,by simpa using e,fun j => by simpa using f j.succ⟩
  rintro (⟨rfl,t,f⟩|⟨p,k,l,e,f⟩)
  · refine ⟨0,t.succ,(Fin.succ_ne_zero _).symm,?_⟩
    intro j; cases j using Fin.cases <;> simp [f]
  refine ⟨k.succ,l.succ,by simpa using e,?_⟩
  intro j
  cases j using Fin.cases <;> simp [p,f]
  exact ⟨(Fin.succ_ne_zero _).symm,(Fin.succ_ne_zero _).symm⟩

lemma twice_mass (n : ℕ) (t : ℝ) :
    (∑ x ∈ Finset.univ.filter twice, mass (fun _ : Fin (n+1) => t) x) =
      n*(n+1:ℝ)/2*t^2 := by
  have h (n : ℕ) (p : Word (Fin n) → Prop) :
      (∑ x ∈ Finset.univ.filter p, mass (fun _ : Fin n => t) x) =
      piece (fun _ : Fin n => t) p (fun _ => 1) := by simp [piece]
  rw [h]
  induction n with
  | zero =>
    have no (x : Word (Fin 1)) : ¬twice x := by
      rintro ⟨i,j,e,_⟩
      exact e (Subsingleton.elim _ _)
    simp [piece,no]
  | succ n ih =>
    have s := tip_mass (fun _ : Fin (n+1) => t) (fun _ => 1)
    rw [bin.const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
    have eq (i : Fin 3) : (fun x : Word (Fin (n+1)) => twice (Fin.cons i x)) = fun x =>
        (i=2 ∧ single x) ∨ (i≠2 ∧ twice x) := funext fun _ => propext twice_cons
    rw [cons_sum,Fin.sum_univ_three]
    norm_num [eq,digit,ih,s]
    ring

end Shannon.Layer.Active.Chain.Cross
