module

public import Shannon.ProjectiveFlags

@[expose] public section

/-! # The center and arm exclusions in the binary plane -/

noncomputable section
namespace Shannon.Layer.Active.Projective
open Tensor Target Flags
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E]
  {x y z : Label (Plane E)} {i j : F} {a b c : Fin 3}

private lemma on_ray (h : valid x) (e : x.1.2.2 = 0) : x.1 = ray x.1.1 := by
  have r : x.1.2.1 ≠ 0 := fun t => h.1 (Prod.ext t e)
  exact Prod.ext rfl (Prod.ext (((show ∀ w : F, w = 0 ∨ w = 1 by decide) _).resolve_left r) e)

private lemma different (h : valid x) (e : follows x y.1) : y.1 ≠ x.1 := by
  intro g
  rw [g] at e
  exact e.elim (fun t => h.2.2.2 t.symm) (fun t => h.2.2.1 (by simpa using t.symm))

private lemma next_ray (h : center x) (g : valid y) (e : follows x y.1) :
    y.1 = ray y.1.1 ∧ y.1.1 ≠ x.1.1 := by
  have t : y.1.2.2 = 0 := by
    rcases e with e|e <;> simp [e,h.2.1,h.2.2]
  have r := on_ray g t
  exact ⟨r,fun k => different h.1 e (r.trans ((congrArg ray k).trans (on_ray h.1 h.2.1).symm))⟩

private lemma no_two (h : center x) (g : center y) (v : valid z) (e : cycle x y z) : False := by
  have p := next_ray h g.1 e.1
  have q := next_ray g v e.2.1
  have l : z.1.1 = x.1.1 := (show ∀ i j k : F, i≠j → k≠i → k=j by decide)
    _ _ _ p.2 q.2
  exact different v e.2.2 ((on_ray h.1 h.2.1).trans ((congrArg ray l).symm.trans q.1.symm))

private lemma normal (h : center x) (e : x.1 = ray i) : down i x.2 = (1,0) := by
  have t : (x.2.1,x.2.2.1) ≠ ((0:F),(0:F)) ∧ (x.2.1,x.2.2.1) ≠ (i,1) := by
    constructor
    · intro h₀
      have u := Prod.mk.inj h₀
      exact h.1.2.2.1 (Prod.ext u.1 (Prod.ext u.2 h.2.2))
    · intro h₀
      have u := Prod.mk.inj h₀
      apply h.1.2.2.2
      rw [e]
      exact Prod.ext u.1 (Prod.ext u.2 h.2.2)
  exact Prod.ext ((show ∀ i a b : F, (a,b)≠(0,0) ∧ (a,b)≠(i,1) → a+i*b=1 by decide)
    _ _ _ t) h.2.2

private lemma common (h : center x) (g : valid y) (v : valid z)
    (f : x.1=y.1) (k : x.1=z.1) (d : x.2+y.2+z.2 = 0 ∨ x.2+y.2+z.2 = x.1) :
    low x.1.1 y := by
  have a := on_ray h.1 h.2.1
  have b := f.symm.trans a
  have c := k.symm.trans a
  refine ⟨b,fun e => ?_⟩
  have gy : center y := ⟨g,by rw [← f]; exact h.2.1,e⟩
  have t : z.2.2.2 = 0 := by
    rcases d with d|d <;> have u := congrArg (fun r : Plane E => r.2.2) d <;>
      simpa [h.2.1,h.2.2,e] using u
  have vz : center z := ⟨v,by rw [← k]; exact h.2.1,t⟩
  have u : down x.1.1 (x.2+y.2+z.2) = 0 := by
    rcases d with d|d
    · rw [d,map_zero]
    · rw [d,a]
      simp [down,ray,double]
  rw [map_add,map_add,normal h a,normal gy b,normal vz c] at u
  exact (show (1:F)+1+1≠0 by decide) (congrArg Prod.fst u)

private lemma alone (h : center x) (g : part b x) : b=0 := by
  have t (i : F) (f : side i x) : False :=
    f.elim (fun e => e.off h.2.1) (fun e => e.2 h.2.2)
  fin_cases b
  · rfl
  · exact (t 0 g).elim
  · exact (t 1 g).elim

private def color (i : F) : Fin 3 := if i=0 then 1 else 2

private lemma lowest (h : low i x) (g : part b x) : b = color i := by
  have t (j : F) (f : side j x) : j=i := by
    rcases f with f|f
    · exact (f.off (congrArg (fun r : Plane E => r.2.2) h.1)).elim
    exact congrArg Prod.fst (f.1.symm.trans h.1)
  fin_cases b
  · exact (h.2 (show center x from g).2.2).elim
  · rw [← t 0 g]; rfl
  · rw [← t 1 g]; rfl

variable [Module F E]

private lemma around (h : center x) (g : part b y) (v : part c z) (e : cycle x y z) :
    b = c := by
  have d := next_ray h g.valid e.1
  have l : low y.1.1 y :=
    ⟨d.1,fun r => no_two h ⟨g.valid,congrArg (fun r : Plane E => r.2.2) d.1,r⟩ v.valid e⟩
  have off := l.next e.2.1
  have t (j : F) (f : side j z) : j = y.1.1 := by
    rcases f with f|f
    · refine (show ∀ i j k : F, i ≠ k → j ≠ k → j = i by decide) _ _ _ d.2 ?_
      intro p
      subst j
      exact f.avoid ((on_ray h.1 h.2.1) ▸ e.2.2)
    exact (off (congrArg (fun r : Plane E => r.2.2) f.1)).elim
  rw [lowest l g]
  fin_cases c
  · exact (off (show center z from v).2.1).elim
  · rw [← t 0 v]; rfl
  · rw [← t 1 v]; rfl

private lemma through (h : center x) (g : part b y) (v : part c z)
    (e : (flags _).H x y z) : b = c := by
  rcases e with ⟨rfl,rfl⟩|⟨p,q,d⟩|e|e
  · rw [alone h g,alone h v]
  · have u : x.2+z.2+y.2 = 0 ∨ x.2+z.2+y.2 = x.1 := by rwa [add_right_comm]
    rw [lowest (common h g.valid v.valid p q d) g,lowest (common h v.valid g.valid q p u) v]
  · exact around h g v e
  · exact (around h v g e).symm

lemma project (h : part a x) (g : part b y) (v : part c z) (e : (flags _).H x y z) :
    Ak 2 a b c := by
  by_cases ha : a=0
  · subst a; exact .inr (.inr (.inl ⟨rfl,through h g v e⟩))
  by_cases hb : b=0
  · subst b; exact .inr (.inr (.inr (.inl ⟨rfl,(through g v h (flags_rotate e)).symm⟩)))
  by_cases hc : c=0
  · subst c; exact .inr (.inr (.inr (.inr ⟨rfl,through v h g (flags_rotate (flags_rotate e))⟩)))
  exact .inr (.inl ⟨ha,hb,hc⟩)

omit [Module F E] in
lemma isolated (h : center x) (g : center y) (v : center z) (e : (flags _).H x y z) :
    x=y ∧ y=z := by
  rcases e with t|⟨p,q,d⟩|e|e
  · exact t
  · exact ((common h g.1 v.1 p q d).2 g.2.2).elim
  · exact (no_two h g v.1 e).elim
  · exact (no_two h v g.1 e).elim

end Shannon.Layer.Active.Projective
