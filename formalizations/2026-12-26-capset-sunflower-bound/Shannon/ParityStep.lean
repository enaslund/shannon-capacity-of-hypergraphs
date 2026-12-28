module

public import Shannon.ParityLift

@[expose] public section

/-!
# The parity recursions at a single position

For the odd output, put the new one-element mask on the singleton
side of an ordered comparison. An incidence with that mask forces
the other two residual masks to agree. For the even output we may
keep all three letters of a ternary line.
-/

noncomputable section
namespace Shannon.Parity
open Tensor Target Region

variable {T : Graph} {V : Global T} {D : Board} {J : Mask} {j : ℕ}
  {a b : ℝ} {x y z : Word}

abbrev Price (V : Global T) (D : Board) (J : Mask) (k : Digit) :=
  Has V (arena D J) (part D J k)

private abbrev cell (D : Board) (J : Mask) (j : ℕ) (a : Fin 2) (b : Digit) :=
  lift D j a (part D J b)

private lemma test {r s t : Fin 2} {u v w : Digit}
    (X : cell D J j r u x) (Y : cell D J j s v y) (Z : cell D J j t w z)
    (h : (arena D (insert j J)).H x y z) : S2 r s t ∧ Ak 2 u v w :=
  ⟨by rw [← X.1,← Y.1,← Z.1]; exact projected (h j),
    signs X.2.2 Y.2.2 Z.2.2 (clear_reads j h)⟩

private def right (D : Board) (J : Mask) (j : ℕ) (x : Word) :=
  cell D J j 1 1 x ∨ cell D J j 0 0 x

private lemma inserted (hj : j ∉ J) (X : Price V D J 1 a) :
    Has V (arena D (insert j J)) (right D J j) (a+(D j).total) := by
  have w := present hj (fun _ e => e.1) (center V D J)
  rw [mul_one] at w
  refine pair (s := false) (absent hj (fun _ e => e.1) X) w
    (fun _ e => Or.inl e) (fun _ e => Or.inr e) ?_
  let f (u : Fin 2) := ![(1 : Fin 2),0] u
  let g (u : Fin 2) := ![(1 : Digit),0] u
  have label : ∀ u : Fin 2, ∀ x,
      ![cell D J j 1 1,cell D J j 0 0] u x → cell D J j (f u) (g u) x := by
    intro u
    fin_cases u <;> exact fun _ h => h
  intro u v w x y z e h k r
  have H := test (label _ _ e) (label _ _ h) (label _ _ k) r
  exact (show ∀ u v w, S2 (f u) (f v) (f w) ∧ Ak 2 (g u) (g v) (g w) →
    split false u v w by unfold f g split S2 Ak; decide) _ _ _ H

private lemma right_test (h : (arena D (insert j J)).H x y z) :
    ∀ u v w : Fin 2, ![cell D J j 0 2,right D J j] u x →
      ![cell D J j 0 2,right D J j] v y → ![cell D J j 0 2,right D J j] w z →
      S2 u v w := by
  let f := ![(0 : Fin 2),1,0]
  let g := ![(2 : Digit),1,0]
  let k := ![(0 : Fin 2),1,1]
  have label : ∀ u : Fin 2, ∀ x, ![cell D J j 0 2,right D J j] u x →
      ∃ r : Fin 3, k r = u ∧ cell D J j (f r) (g r) x := by
    intro u x
    fin_cases u
    · exact fun a => ⟨0,rfl,a⟩
    · rintro (a | b)
      · exact ⟨1,rfl,a⟩
      · exact ⟨2,rfl,b⟩
  intro u v w a b c
  obtain ⟨r,rfl,hr⟩ := label _ _ a
  obtain ⟨s,rfl,hs⟩ := label _ _ b
  obtain ⟨t,rfl,ht⟩ := label _ _ c
  exact (show ∀ r s t, S2 (f r) (f s) (f t) ∧ Ak 2 (g r) (g s) (g t) →
    S2 (k r) (k s) (k t) by unfold f g k S2 Ak; decide) _ _ _ (test hr hs ht h)

theorem odd_step (hj : j ∉ J) (X : Price V D J 1 a) (Y : Price V D J 2 b) :
    Price V D (insert j J) 1 (S V ((D j).total*b) (a+(D j).total)) := by
  rw [ordered_value _ _ _ (add_pos X.pos (D j).positive)]
  refine pair (s := true) (present hj (fun _ e => e.1) Y) (inserted hj X)
    (fun _ h => part_lift hj h) ?_ ?_
  · rintro x (h | h) <;> exact part_lift hj h
  · exact fun u v w _ _ _ e f g h => right_test h u v w e f g

theorem even_step (hj : j ∉ J) (X : Price V D J 1 a) (Y : Price V D J 2 b) :
    Price V D (insert j J) 2 (S V ((D j).total*a) b) := by
  rw [ordered_value _ _ _ Y.pos]
  refine pair (s := true) (present hj (fun _ e => e.1) X) (absent hj (fun _ e => e.1) Y)
    (fun _ h => part_lift hj h) (fun _ h => part_lift hj h) ?_
  have label : ∀ u : Fin 2, ∀ x, ![cell D J j 0 1,cell D J j 1 2] u x → bit (x j) = u := by
    intro u
    fin_cases u <;> exact fun _ h => h.1
  intro u v w x y z e f g h
  rw [← label _ _ e,← label _ _ f,← label _ _ g]
  exact projected (h j)

theorem trit_step (hj : j ∉ J) (ht : (D j).trit)
    (X : Price V D J 1 a) (Y : Price V D J 2 b) :
    Price V D (insert j J) 2 (K V ((D j).weight*a) ((D j).weight*a) b) := by
  let P (i : Digit) := paint D j i (part D J (if i = 2 then 2 else 1))
  refine combine _ (refl D _) ternary (P := P)
    (w := ![(D j).weight*a,(D j).weight*a,b]) ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact paint_price hj (t := 0) (Or.inr (Or.inl rfl)) (fun _ e => e.1) X
    · exact paint_price hj (t := 1) (Or.inr (Or.inr ht)) (fun _ e => e.1) X
    · have h := paint_price hj (t := 2) (Or.inl rfl) (fun _ e => e.1) Y
      rw [show (D j).mass 2 = 1 by rfl,one_mul] at h
      exact h
  · intro i w e
    have h := part_lift hj (paint.bit_eq e)
    fin_cases i <;> exact h
  · intro r s t x y z a b c h
    have e := h j
    rw [a.1,b.1,c.1,Site.reads,ite_eq_left ht] at e
    exact e

end Shannon.Parity
