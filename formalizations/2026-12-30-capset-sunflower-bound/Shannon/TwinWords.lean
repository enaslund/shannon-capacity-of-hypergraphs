module

public import Shannon.TwinPrice
public import Shannon.ChainPlan
public import Shannon.TagSplit

@[expose] public section

/-!
# Crossings between successive groups of words
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Twin
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y z : Word ι}
attribute [local instance high] choiceEq
variable {a : Fin 3} {A : Rows (Ambient ι j)} {l : Slot ι}

def window (a : Fin 3) (A : Rows (Ambient ι j)) (n : ℕ) :=
  Finset.univ.filter fun x => res x = a ∧
    ((single x ∧ n ≤ (up x).val) ∨
      (binary x ∧ n ≤ (down x).val ∧ pick allowed (down x).val A (chart j x)))

lemma win : x ∈ window a A n ↔ res x = a ∧
    ((single x ∧ n ≤ (up x).val) ∨
      (binary x ∧ n ≤ (down x).val ∧ pick allowed (down x).val A (chart j x))) := by
  simp [window]

def group (a : Fin 3) (A : Rows (Ambient ι j)) (n : ℕ) (P Q : Test (Ambient ι j)) :=
  keep (chart j) (flags a n) (route (late P) (n+2) A) ∪ keep (chart j) (marks a n) (pick Q n A)

variable {P Q : Test (Ambient ι j)}

lemma mem : x ∈ group a A n P Q ↔ res x = a ∧
    ((single x ∧ (up x).val = n ∧ route (late P) (n+2) A (chart j x)) ∨
     (binary x ∧ (down x).val = n ∧ pick Q n A (chart j x))) := by
  simp only [group,Finset.mem_union,kept,in_flags,in_marks,up,down]
  tauto

omit [Finite E] in
lemma steps_mono {P Q : Test E} (e : ∀ A X, P A X → Q A X) {A : Rows E} {X : Flag E}
    (h : steps P r A X) : steps Q r A X := by
  induction r generalizing A X with
  | zero => exact e _ _ h
  | succ r ih => exact ⟨h.1,ih h.2⟩

lemma incl (e : ∀ B Z, Q B Z → allowed B Z) :
    group a A n P Q ⊆ window a A n := by
  intro i hi
  obtain ⟨f,t⟩ := mem.mp hi
  refine win.mpr ⟨f,t.imp (fun p => ⟨p.1,p.2.1.ge⟩) ?_⟩
  rintro ⟨q,g,h⟩
  rw [g]
  exact ⟨q,le_rfl,steps_mono (P := insert Q) (Q := insert allowed)
    (fun _ _ u => ⟨u.1,e _ _ u.2⟩) h⟩

lemma roll : window a A (n+1) ⊆ window a A n := by
  intro i hi
  obtain ⟨e,h⟩ := win.mp hi
  exact win.mpr ⟨e,h.imp (fun p => ⟨p.1,by have := p.2; omega⟩)
    (fun p => ⟨p.1,by have := p.2.1; omega,p.2.2⟩)⟩

omit [Fintype ι] [DecidableEq ι] in
lemma clash (h : binary x) (s : single x) : False := by
  obtain ⟨i,hi⟩ := s
  exact h i ((hi i).2 rfl)

lemma disjoint : Disjoint (window a A (n+1)) (group a A n P Q) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  rcases (win.mp hi).2 with ⟨s,f⟩|⟨s,f,_⟩ <;>
    rcases (mem.mp hj).2 with ⟨t,g,_⟩|⟨t,g,_⟩
  · omega
  · exact clash t s
  · exact clash s t
  · omega

def FitsTest (a : Fin 3) (A : Rows (Ambient ι j)) (n d : ℕ) (s : Finset (Word ι)) : Prop :=
  ∀ ⦃i⦄, i ∈ s → i ∈ window a A n ∧ (single i → (up i).val = n →
    route (late (flagOne d)) (n+2) A (chart j i))

lemma FitsTest.unite {s u : Finset (Word ι)} (p : FitsTest a A n d s) (q : FitsTest a A n d u) :
    FitsTest a A n d (s ∪ u) :=
  fun _ hi => (Finset.mem_union.mp hi).elim (fun h => p h) (fun h => q h)

lemma suffix : FitsTest a A n d (window a A (n+1)) := by
  intro i hi
  refine ⟨roll hi,fun s f => ?_⟩
  rcases (win.mp hi).2 with ⟨_,p⟩|⟨t,_⟩
  · omega
  exact (clash t s).elim

lemma fits (q : ∀ B Z, Q B Z → allowed B Z) (p : ∀ B Z, P B Z → hit (B d) Z.2) :
    FitsTest a A n d (group a A n P Q) := by
  intro i hi
  refine ⟨incl q hi,fun s _ => ?_⟩
  rcases (mem.mp hi).2 with ⟨_,_,h⟩|⟨t,_⟩
  · generalize n+2 = r at *
    generalize chart j i = X at *
    clear * - p h
    induction r generalizing X A with
    | zero => exact p _ _ h
    | succ r ih =>
      rw [route] at h ⊢
      exact h.imp_right fun x => ⟨x.1,ih _ x.2⟩
  exact (clash t s).elim

lemma crossing {s : Finset (Word ι)} {t : ℕ} (p : FitsTest a A n d s)
    (q : FitsTest a A n t (group a A n P Q))
    (dt : d=0 ∧ t=1 ∨ d=1 ∧ t=0) :
    Apart (words ι) (window a A (n+1)) s (group a A n P Q) := by
  intro x y z hx hy hz e
  obtain ⟨rx,hx⟩ := win.mp hx
  obtain ⟨my,py⟩ := p hy
  obtain ⟨ry,hy'⟩ := win.mp my
  obtain ⟨rz,hz'⟩ := mem.mp hz
  rcases hx with ⟨sx,ex⟩|⟨sx,ex,px⟩ <;>
    rcases hy' with ⟨sy,ey⟩|⟨sy,ey,_⟩ <;>
    rcases hz' with ⟨sz,ez,_⟩|⟨sz,ez,_⟩
  · have h := ranks_equal sz sx sy (rot (rot e)) (rz.trans rx.symm)
    unfold up at ex ez; dsimp at ex ez; omega
  · rcases pair j sz sx sy (rot (rot e)) (rx.trans ry.symm) with ⟨f,_⟩|⟨f,_⟩ <;>
      unfold up at ex <;> unfold down at ez <;> dsimp at ex ez <;> omega
  · rcases pair j sy sz sx (rot e) (rz.trans rx.symm) with ⟨f,g,_⟩|⟨f,g,_⟩ <;>
      unfold up at ex ez <;> dsimp at ex ez <;> omega
  · exact no_mixed sy sz sx (rot e) (ry.trans rz.symm)
  · rcases pair j sx sy sz e (ry.trans rz.symm) with ⟨f,g,h⟩|⟨f,g,_⟩
    · have ne : (down x).val = n+3 := by unfold up at ez; unfold down; dsimp at ez ⊢; omega
      have ny : (up y).val = n := by unfold up at ez ⊢; dsimp at ez ⊢; omega
      rw [ne] at px
      rcases dt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Below.conflict h px (py sy ny) ((q hz).2 sz ez) (fun _ _ h => h) (fun _ _ h => h)
      have h' : Below (chart j x) (chart j z) (chart j y) :=
        ⟨h.equal.symm,(sup_comm _ _).trans h.span,h.right,h.left⟩
      exact Below.conflict h' px ((q hz).2 sz ez) (py sy ny)
        (fun _ _ h => h) (fun _ _ h => h)
    · unfold up at ez; unfold down at ex; dsimp at ez ex; omega
  · exact no_mixed sz sx sy (rot (rot e)) (rz.trans rx.symm)
  · exact no_mixed sx sy sz e (rx.trans ry.symm)
  · obtain ⟨rfl,rfl⟩ := binary_diag sx sy sz e
    omega

end Shannon.Layer.Active.Chain.Twin
