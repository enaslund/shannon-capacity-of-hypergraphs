module

public import Shannon.ParityStart

@[expose] public section

/-!
# A triangle comparison on three or four sites

With no position present exactly once, three two-element masks
are either identical or the three edges of a triangle. Opposite edges
in the complete graph on four vertices have the same color. Each
color class contributes the sum of the weights of its edges.
-/

noncomputable section
namespace Shannon.Parity
open Tensor Target Region

private abbrev Label := Fin 3 × Bool

private def ends : Label → Fin 4 × Fin 4
  | (i,false) => ![(0,1),(0,2),(1,2)] i
  | (i,true)  => ![(2,3),(1,3),(0,3)] i

private def flag (t : Fin 4) (l : Label) : Fin 2 :=
  if t = (ends l).1 ∨ t = (ends l).2 then 0 else 1

private theorem triangle :
    ∀ a b c : Label, (∀ t, S2 (flag t a) (flag t b) (flag t c)) → C3 a.1 b.1 c.1 := by
  unfold S2 C3
  decide +kernel

variable {T : Graph} {V : Global T} {D : Board} {J : Mask} {a : Fin 4 → ℕ}

private def colored (a : Fin 4 → ℕ) (D : Board) (J : Mask) (i : Digit) (x : Word) :=
  ∃ b, exactMask D J {a (ends (i,b)).1,a (ends (i,b)).2} x

private lemma check (ha : Function.Injective a) {l : Label} {x : Word}
    (h : exactMask D J {a (ends l).1,a (ends l).2} x) (t : Fin 4) :
    bit (x (a t)) = flag t l := by
  simp only [mask_bit h,Finset.mem_insert,Finset.mem_singleton,ha.eq_iff,flag]

private lemma colored_gate (ha : Function.Injective a) {w : Digit → ℝ}
    (P : ∀ i, Has V (arena D J) (colored a D J i) (w i)) :
    Price V D J 2 (ternary.price V w) := by
  refine combine _ (refl D J) ternary P ?_ ?_
  · rintro i x ⟨b,h⟩
    have ne : ∀ l : Label, (ends l).1 ≠ (ends l).2 := by decide
    exact edge_part (ha.ne (ne (i,b))) h
  · rintro i j k x y z ⟨u,hx⟩ ⟨v,hy⟩ ⟨w,hz⟩ h
    apply triangle (i,u) (j,v) (k,w)
    intro t
    rw [← check (l := (i,u)) ha hx,← check (l := (j,v)) ha hy,
      ← check (l := (k,w)) ha hz]
    exact projected (h (a t))

private lemma one_edge (V : Global T) (D : Board) (ha : Function.Injective a)
    (i : Digit) (u v : Fin 4) (he : ends (i,false) = (u,v))
    (h : ({a u,a v} : Mask) ⊆ J) :
    Has V (arena D J) (colored a D J i) ((D (a u)).total * (D (a v)).total) := by
  have hn : (ends (i,false)).1 ≠ (ends (i,false)).2 :=
    (by decide : ∀ l : Label, (ends l).1 ≠ (ends l).2) _
  rw [he] at hn
  apply (edge V D (ha.ne hn) h).weaken
  intro x hx
  exact ⟨false,by rw [he]; exact hx⟩

private lemma two_edges (V : Global T) (D : Board) (ha : Function.Injective a)
    (i : Digit) (s t u v : Fin 4)
    (he : ends (i,false) = (s,t)) (hf : ends (i,true) = (u,v))
    (h : ({a s,a t} : Mask) ⊆ J) (g : ({a u,a v} : Mask) ⊆ J) :
    Has V (arena D J) (colored a D J i)
      ((D (a s)).total * (D (a t)).total + (D (a u)).total * (D (a v)).total) := by
  have hn := (by decide : ∀ i : Digit, ∀ s t u v : Fin 4,
    ends (i,false) = (s,t) → ends (i,true) = (u,v) →
    s ≠ t ∧ u ≠ v ∧ s ≠ u ∧ s ≠ v ∧ t ≠ u ∧ t ≠ v) i s t u v he hf
  rcases hn with ⟨hst,huv,hsu,hsv,htu,htv⟩
  refine disjoint_add ?_ (by simp) (by simp) (edge V D (ha.ne hst) h)
    (edge V D (ha.ne huv) g) ?_ ?_
  · simp [Finset.disjoint_left,ha.eq_iff,hsu,hsv,htu,htv]
  · exact fun x hx => ⟨false,by rw [he]; exact hx⟩
  · exact fun x hx => ⟨true,by rw [hf]; exact hx⟩

theorem three (V : Global T) (D : Board) {i j k : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Price V D {i,j,k} 2 (K V ((D i).total * (D j).total)
      ((D i).total * (D k).total) ((D j).total * (D k).total)) := by
  let a : Fin 4 → ℕ := ![i,j,k,i+j+k+1]
  have ha : Function.Injective a := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [a] <;> omega
  apply colored_gate ha
  intro l
  fin_cases l
  · exact one_edge V D ha 0 0 1 rfl (by simp [a])
  · exact one_edge V D ha 1 0 2 rfl (by simp [a])
  · exact one_edge V D ha 2 1 2 rfl (by simp [a])

theorem four (V : Global T) (D : Board) {i j k l : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Price V D {i,j,k,l} 2
      (K V ((D i).total*(D j).total + (D k).total*(D l).total)
        ((D i).total*(D k).total + (D j).total*(D l).total)
        ((D i).total*(D l).total + (D j).total*(D k).total)) := by
  let a : Fin 4 → ℕ := ![i,j,k,l]
  have ha : Function.Injective a := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [a] <;> omega
  rw [add_comm ((D i).total*(D l).total)]
  apply colored_gate ha
  intro n
  fin_cases n
  · exact two_edges V D ha 0 0 1 2 3 rfl rfl (by simp [a,Finset.subset_iff]) (by simp [a,Finset.subset_iff])
  · exact two_edges V D ha 1 0 2 1 3 rfl rfl (by simp [a,Finset.subset_iff]) (by simp [a,Finset.subset_iff])
  · exact two_edges V D ha 2 1 2 0 3 rfl rfl (by simp [a,Finset.subset_iff]) (by simp [a,Finset.subset_iff])

end Shannon.Parity
