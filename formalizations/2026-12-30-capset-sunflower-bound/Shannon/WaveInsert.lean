module

public import Shannon.WaveMasks

@[expose] public section

/-!
# Insertion on a signed product

Take the ordered or ternary step on a fresh copy of the factor,
then put it in its designated position in the common product.
-/

noncomputable section
namespace Shannon.Axial.Wave.Masks
open Tensor Target Region
open Parity (Digit Word Mask Site)

variable {V : Global cap} {h a b : ℝ} {D : Parity.Board} {J : Mask} {j : ℕ}

def flip (t : Digit) : Bit := if t = 2 then 0 else 1

private lemma change_key (s : Digit) (w : Word) (hj : j ∉ J) (t : Digit) :
    label s (Parity.mask (insert j J) (Function.update w j t)) =
      if flip t = 1 then turn (label s (Parity.mask J w)) else label s (Parity.mask J w) := by
  have e : Parity.mask (insert j J) (Function.update w j t) =
      if t = 2 then Parity.mask J w else insert j (Parity.mask J w) := by
    ext i
    by_cases g : i = j
    · subst i
      split <;> simp_all [Parity.mask]
    · split <;> simp [Parity.mask,g]
  rw [e,flip]
  split
  · rfl
  · exact next _ (fun u => hj (Finset.mem_filter.mp u).1)

private lemma place {γ : Type} (I : Position γ) {diag}
    (f : γ → Digit) (hj : j ∉ J)
    (hd : ∀ i k l, Site.reads (D j).trit (f i) (f k) (f l) → I.host.H i k l)
    (hw : ∀ i, (D j).mass (f i) = I.host.w i)
    (hk : ∀ i, flip (f i) = I.key i)
    {i : Digit} {p : Bit × Digit → Bool}
    (H : ∀ r s, p (r,s) → (if r = 1 then turn s else s) = i)
    (X : ((rack h D J).up I diag).Earn V p a) : Earn V h D (insert j J) i a := by
  refine Has.embed X (fun z => (z.2.1,Function.update z.2.2 j (f z.1))) ?_ ?_ ?_
  · rintro ⟨u,s,w⟩ hp
    change (label s (Parity.mask _ _) == i) = true
    rw [beq_iff_eq,change_key _ _ hj,hk]
    exact H _ _ hp
  · rintro ⟨u,r,x⟩ ⟨v,s,y⟩ ⟨w,t,z⟩ _ _ _ ⟨e,g⟩
    refine ⟨hd _ _ _ ?_,e,?_⟩
    · simpa only [Function.update_self] using g j (Finset.mem_insert_self ..)
    intro i hi
    simpa only [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)] using
      g i (Finset.mem_insert_of_mem hi)
  · rintro ⟨u,s,x⟩ _
    simp only [rack,Board.up,prod,field,Parity.arena,Finset.prod_insert hj,Function.update_self,hw]
    rw [mul_left_comm]
    congr 2
    apply Finset.prod_congr rfl
    exact fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]

private lemma binary (hj : j ∉ J) (e : (D j).trit = false)
    {i : Digit} {p : Bit × Digit → Bool}
    (H : ∀ r s, p (r,s) → (if r = 1 then turn s else s) = i)
    (X : ((rack h D J).bit (D j).weight).Earn V p a) : Earn V h D (insert j J) i a := by
  refine place (orderedPos _) ![0,2] hj ?_ ?_ ?_ H X
  · rw [e]
    unfold Site.reads Parity.bit
    intro u v w
    fin_cases u <;> fin_cases v <;> fin_cases w <;> exact id
  · intro u
    fin_cases u <;> rfl
  · intro i; fin_cases i <;> rfl

private lemma triple (hj : j ∉ J) (e : (D j).trit = true) (u : (D j).weight = 1)
    {i : Digit} {p : Bit × Digit → Bool}
    (H : ∀ r s, p (r,s) → (if r = 1 then turn s else s) = i)
    (X : (rack h D J).tri.Earn V p a) : Earn V h D (insert j J) i a := by
  refine place trit id hj ?_ ?_ (by decide) H X
  · rw [e]
    exact fun _ _ _ => id
  · simp [trit,Site.mass,u]

lemma oddBit (A : Earn V h D J 1 a) (B : Earn V h D J 2 b)
    (hj : j ∉ J) (e : (D j).trit = false) :
    Earn V h D (insert j J) 1 (S V ((D j).weight*b) (a+(D j).weight)) := by
  have x := Board.Earn.insertBit B A (by decide) one_pos (D j).pos
  rw [mul_one] at x
  exact binary hj e (by decide) x

lemma evenBit (A : Earn V h D J 1 a) (B : Earn V h D J 2 b)
    (hj : j ∉ J) (e : (D j).trit = false) :
    Earn V h D (insert j J) 2 (S V ((D j).weight*a) b) :=
  binary hj e (by decide) (Board.Earn.ordered A B (D j).pos)

lemma oddTrit (A : Earn V h D J 1 a) (B : Earn V h D J 2 b)
    (hj : j ∉ J) (e : (D j).trit = true) (u : (D j).weight = 1) :
    Earn V h D (insert j J) 1 (S V (2*b) (a+2)) := by
  have x := Board.Earn.insertTrit B A (by decide) one_pos
  rw [mul_one] at x
  exact triple hj e u (by decide) x

lemma evenTrit (A : Earn V h D J 1 a) (B : Earn V h D J 2 b)
    (hj : j ∉ J) (e : (D j).trit = true) (u : (D j).weight = 1) :
    Earn V h D (insert j J) 2 (K V a a b) :=
  triple hj e u (by decide) (Board.Earn.ternary A B)

end Shannon.Axial.Wave.Masks
