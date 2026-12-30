module

public import Shannon.ParityHost

@[expose] public section

/-!
# Adjoining a position to a mask

At a ternary position the two present letters form an independent
pair. We can take them together, or keep the two lifts separate for
a ternary comparison.
-/

noncomputable section
namespace Shannon.Parity
open Tensor Target Region

variable {T : Graph} {V : Global T} {D : Board} {J : Mask} {j : ℕ}
  {p : Word → Prop} {a : ℝ} {x y z : Word} {l : Digit}

def clear (j : ℕ) (x : Word) := Function.update x j 2

def paint (D : Board) (j : ℕ) (t : Digit) (p : Word → Prop) (x : Word) :=
  x j = t ∧ (t = 2 ∨ t = 0 ∨ (D j).trit) ∧ p (clear j x)

def lift (D : Board) (j : ℕ) (u : Fin 2) (p : Word → Prop) (x : Word) :=
  bit (x j) = u ∧ (x j = 2 ∨ x j = 0 ∨ (D j).trit) ∧ p (clear j x)

lemma paint.bit_eq {t : Digit} (h : paint D j t p x) : lift D j (bit t) p x := by
  unfold lift
  rw [h.1]
  exact ⟨rfl,h.2⟩

lemma clear_reads (j : ℕ) (h : (arena D (insert j J)).H x y z) :
    (arena D J).H (clear j x) (clear j y) (clear j z) := by
  intro i
  by_cases hi : i = j
  · subst i
    simpa only [clear,Function.update_self] using (refl D J (fun _ => 2) j)
  simpa only [clear,Function.update_of_ne hi] using h i

lemma paint_price (hj : j ∉ J) {t : Digit} (ht : t = 2 ∨ t = 0 ∨ (D j).trit)
    (hp : ∀ x, p x → Good D J x) (A : Has V (arena D J) p a) :
    Has V (arena D (insert j J)) (paint D j t p) ((D j).mass t * a) := by
  have outside : ∀ x, p x → x j = 2 := by
    intro x hx
    by_contra hn
    exact hj (hp x hx j hn).1
  have h : 0 < (D j).mass t := by
    unfold Site.mass
    split
    · exact zero_lt_one
    · exact (D j).pos
  refine A.scaled h (fun x => Function.update x j t) ?_ ?_ ?_
  · intro x hx
    refine ⟨Function.update_self ..,ht,?_⟩
    simpa only [clear,Function.update_idem,← outside x hx,Function.update_eq_self] using hx
  · intro x y z hx hy hz e i
    by_cases hi : i = j
    · subst i
      rw [outside y hy,outside z hz,← outside x hx]
      exact refl D J x j
    simpa only [Function.update_of_ne hi] using e i
  · intro x _
    simp only [arena,Finset.prod_insert hj,Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]

lemma present (hj : j ∉ J) (hp : ∀ x, p x → Good D J x)
    (A : Has V (arena D J) p a) :
    Has V (arena D (insert j J)) (lift D j 0 p) ((D j).total * a) := by
  have H := paint_price hj (t := 0) (Or.inr (Or.inl rfl)) hp A
  change Has _ _ _ ((D j).weight * a) at H
  rw [Site.total]
  split
  next h =>
    have B := paint_price hj (t := 1) (Or.inr (Or.inr h)) hp A
    change Has _ _ _ ((D j).weight * a) at B
    rw [two_mul,add_mul]
    refine pair (s := false) H B (fun _ e => e.bit_eq) (fun _ e => e.bit_eq) ?_
    have label : ∀ u : Fin 2, ∀ w,
        ![paint D j 0 p,paint D j 1 p] u w → w j = ![(0 : Digit),1] u := by
      intro u w
      fin_cases u <;> exact fun e => e.1
    intro u v w x y z e f g r
    have t := r j
    rw [label _ _ e,label _ _ f,label _ _ g,h] at t
    exact (by unfold Site.reads split C3 S2; decide :
      ∀ u v w : Fin 2, Site.reads true (![0,1] u) (![0,1] v) (![0,1] w) → split false u v w) _ _ _ t
  next => exact H.weaken fun _ e => e.bit_eq

lemma absent (hj : j ∉ J) (hp : ∀ x, p x → Good D J x)
    (A : Has V (arena D J) p a) :
    Has V (arena D (insert j J)) (lift D j 1 p) a := by
  have h := paint_price hj (t := 2) (Or.inl rfl) hp A
  rw [show (D j).mass 2 = 1 by rfl,one_mul] at h
  exact h.weaken fun _ e => e.bit_eq

lemma good_lift {u} (hp : ∀ x, p x → Good D J x) (h : lift D j u p x) :
    Good D (insert j J) x := by
  intro i hi
  by_cases he : i = j
  · subst i
    exact ⟨Finset.mem_insert_self ..,h.2.1.resolve_left hi⟩
  have H := hp _ h.2.2 i
  simp only [clear, Function.update_of_ne he] at H
  exact ⟨Finset.mem_insert_of_mem (H hi).1,(H hi).2⟩

lemma mask_lift (hj : j ∉ J) (x : Word) :
    mask (insert j J) x = if bit (x j) = 0 then insert j (mask J (clear j x))
      else mask J (clear j x) := by
  ext i
  by_cases he : i = j
  · subst i
    by_cases h : x j = 2 <;> simp [mask,bit,h,hj]
  split <;> simp only [mask,Finset.mem_insert,he,false_or] <;>
    rw [Finset.mem_filter, Finset.mem_filter,clear,Function.update_of_ne he] <;> simp [he]

def next (t : Fin 2) (i : Digit) : Digit :=
  if t = 0 then (if i = 1 then 2 else 1) else i

lemma part_lift {u} (hj : j ∉ J) (h : lift D j u (part D J l) x) :
    part D (insert j J) (next u l) x := by
  refine ⟨good_lift (fun _ e => e.1) h,?_⟩
  rw [mask_lift hj,h.1,← h.2.2.2,next]
  split
  · have h' : j ∉ mask J (clear j x) := fun e => hj (Finset.mem_of_mem_filter j e)
    rw [kind,ite_eq_right (Finset.insert_nonempty ..).ne_empty,Finset.card_insert_of_notMem h']
    generalize mask J (clear j x) = M
    by_cases he : M = ∅
    · subst M
      decide
    rw [kind,ite_eq_right he]
    rcases (show M.card % 2 = 0 ∨ M.card % 2 = 1 by omega) with h | h
    · simp [h,show (M.card+1) % 2 = 1 by omega]
    · simp [h,show (M.card+1) % 2 = 0 by omega]
  · rfl

end Shannon.Parity
