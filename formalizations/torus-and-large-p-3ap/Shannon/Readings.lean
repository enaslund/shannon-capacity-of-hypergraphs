module

public import Shannon.ProjectedPrices
public import Shannon.Definitions

@[expose] public section

/-! # Ordered measurements on a finite set of branches -/

namespace Shannon
noncomputable section
open Set MeasureTheory

variable [p : Policy]

/-- Run the measurements in order. At each step all the preceding ties
are kept so that the next convexity inequality can be applied. -/
lemma ReadsTo.tested {n} {E : Set (Torus n)} {R} (h : ReadsTo p.split E R) :
    Tested (inside E) R := by
  obtain ⟨s,b,w,c,D,hm,hr⟩ := h
  let tie (i) (x y z) :=
    w i x = w i y ∧ w i y = w i z ∧ (p.split → x ∈ D i → c i x = c i y)
  let T (k : ℕ) : Weak (Torus n) := fun x y z =>
    inside E x y z ∧ ∀ i : Fin s, i.val < k → tie i x y z
  have aux (k) (hk : k ≤ s) : Tested (inside E) (T k) := by
    induction k with
    | zero => exact .done fun _ _ _ h => ⟨h,by simp⟩
    | succ k ih =>
      let i : Fin s := ⟨k,hk⟩
      have hh (x y z) (h : T k x y z) :=
        (hr x h.1.1 y h.1.2.1 z h.1.2.2.1 h.1.2.2.2).1 i h.2
      apply (ih (by omega)).trans
      let U : Weak (Torus n) := fun x y z =>
        T k x y z ∧ w i x = w i y ∧ w i y = w i z
      have hu : Tested (T k) U :=
        (Staged.measure _ (hm i).1 (fun x y z h => (hh x y z h).1)).tested
      have hd : Tested U (fun x y _ => p.split → x ∈ D i → c i x = c i y) := by
        by_cases ok : p.split
        · have a (x y z) (h : U x y z) := (hh x y z h.1).2 ok h.2.1 h.2.2
          exact .check ok (c i) (hm i).2.1 b (D i) (hm i).2.2
            (fun x y z h => ⟨(a x y z h).1,(a x y z h).2.1⟩)
            (fun x y z h => (a x y z h).2.2) (.done fun _ _ _ h _ => h.2)
        exact .done fun _ _ _ _ ok' => (ok ok').elim
      apply (hu.both (hu.trans hd)).mono
      rintro x y z ⟨⟨h,xy,yz⟩,hc⟩
      refine ⟨h.1,?_⟩
      intro j hj
      rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with e|e
      · rw [show j = i from Fin.ext e]
        exact ⟨xy,yz,hc⟩
      exact h.2 j e
  apply (aux s le_rfl).mono
  rintro x y z ⟨⟨a,b,c,e⟩,hh⟩
  exact (hr x a y b z c e).2 fun i => hh i i.isLt

/-- A shift which is constant on surviving progressions cancels in every
character comparison. -/
lemma Tested.shift {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    {R S : Weak Y} (h : Tested R S) (g : X →+ Y) (hg : Measurable g)
    {u : X → Y} (hu : Measurable (fun x => g x + u x)) :
    Tested (fun x y z => (u x = u y ∧ u y = u z) ∧
      R (g x + u x) (g y + u y) (g z + u z))
      (fun x y z => S (g x + u x) (g y + u y) (g z + u z)) := by
  induction h with
  | done a => exact .done fun _ _ _ h => a _ _ _ h.2
  | read f hf a _ ih =>
    exact .read (fun x => f (g x + u x)) (hf.comp hu)
      (fun _ _ _ h => a _ _ _ h.2) (ih.weaken fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
  | check ok f hf B E he c a _ ih =>
    refine .check ok (f.comp g) (hf.comp hg) B ((fun x => g x + u x) ⁻¹' E)
      (he.preimage hu) (fun _ _ _ h => c _ _ _ h.2) ?_ (ih.weaken ?_)
    · intro x y z h hx
      have b := a _ _ _ h.2 hx
      rwa [map_add,map_add,smul_add,smul_add,h.1.1,add_left_inj] at b
    intro x y z h
    exact ⟨h.1.1,h.1.2,fun hx => by
      rw [map_add,map_add,h.1.1.1,add_left_inj]
      exact h.2 hx⟩

end
end Shannon
