module

public import Shannon.ChainRanks

@[expose] public section

/-!
# The ordered split at a fixed realization of the rows

Only binary words can move from the singleton to the doubled side.
Every mixed reading within the doubled side now lies in just one
of the groups indexed by the higher rank.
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

attribute [local instance high] choiceEq
variable {a : Fin 3} {A : Rows (Ambient ι j)}


abbrev Slot (ι : Type) [Fintype ι] := Fin (Fintype.card ι+2)

def up (x : Word ι) : Slot ι := ⟨(ones x).card,by
  have := Finset.card_le_univ (ones x); omega⟩

def down (x : Word ι) : Slot ι := ⟨(ones x).card+1,by
  have := Finset.card_le_univ (ones x); omega⟩

def cohort (a : Fin 3) (A : Rows (Ambient ι j)) (l : Slot ι) :=
  keep (chart j) (flags a l.val) (play (l.val+3) A) ∪
  keep (chart j) (marks a l.val) (promote l.val A)

def ordinarySide (a : Fin 3) (A : Rows (Ambient ι j)) :=
  (byRes binary a).filter fun x => ¬ promote (down x).val A (chart j x)

def busy (a : Fin 3) (A : Rows (Ambient ι j)) :=
  Finset.univ.biUnion (cohort a A)

variable {i k l : Slot ι}

lemma member : x ∈ cohort a A l ↔ res x = a ∧
    ((single x ∧ up x = l ∧ play (l.val+3) A (chart j x)) ∨
     (binary x ∧ down x = l ∧ promote l.val A (chart j x))) := by
  simp only [cohort,Finset.mem_union,kept,in_flags,in_marks,Fin.ext_iff,up,down]
  tauto

lemma idle : x ∈ ordinarySide a A ↔ binary x ∧ res x = a ∧ ¬ promote (down x).val A (chart j x) := by
  simp [ordinarySide,byRes,and_assoc]

lemma occupied : x ∈ busy a A ↔ ∃ l, x ∈ cohort a A l := by simp [busy]

lemma mixed {x y z : Word ι} (hx : binary x) (ex : down x = i)
    (px : promote i.val A (chart j x))
    (hy : single y) (ey : up y = k) (py : play (k.val+3) A (chart j y))
    (hz : single z) (ez : up z = l) (pz : play (l.val+3) A (chart j z))
    (h : (words ι).H x y z) (e : res y = res z) : i=k ∧ k=l := by
  subst i k l
  rcases pair j hx hy hz h e with ⟨u,v,p⟩|⟨u,v,_⟩
  · rw [show (up y).val+3=(down x).val by unfold up down; dsimp; omega] at py
    rw [show (up z).val+3=(down x).val by unfold up down; dsimp; omega] at pz
    exact (p.exclude px py pz).elim
  · exact ⟨Fin.ext u.symm,Fin.ext (u.trans v.symm)⟩

lemma grouped (hx : x ∈ cohort a A i) (hy : y ∈ cohort a A k)
    (hz : z ∈ cohort a A l) (e : (words ι).H x y z) : i=k ∧ k=l := by
  obtain ⟨rx,hx⟩ := member.mp hx
  obtain ⟨ry,hy⟩ := member.mp hy
  obtain ⟨rz,hz⟩ := member.mp hz
  rcases hx with ⟨sx,ex,px⟩|⟨sx,ex,px⟩ <;>
    rcases hy with ⟨sy,ey,py⟩|⟨sy,ey,py⟩ <;>
    rcases hz with ⟨sz,ez,pz⟩|⟨sz,ez,pz⟩
  · subst i k l
    exact ⟨Fin.ext (ranks_equal sx sy sz e (rx.trans ry.symm)),
      Fin.ext (ranks_equal sy sz sx (rot e) (ry.trans rz.symm))⟩
  · obtain ⟨u,v⟩ := mixed sz ez pz sx ex px sy ey py (rot (rot e)) (rx.trans ry.symm)
    exact ⟨v,(u.trans v).symm⟩
  · obtain ⟨u,v⟩ := mixed sy ey py sz ez pz sx ex px (rot e) (rz.trans rx.symm)
    exact ⟨(u.trans v).symm,u⟩
  · exact (no_mixed sy sz sx (rot e) (ry.trans rz.symm)).elim
  · exact mixed sx ex px sy ey py sz ez pz e (ry.trans rz.symm)
  · exact (no_mixed sz sx sy (rot (rot e)) (rz.trans rx.symm)).elim
  · exact (no_mixed sx sy sz e (rx.trans ry.symm)).elim
  · obtain ⟨rfl,rfl⟩ := binary_diag sx sy sz e
    exact ⟨ex.symm.trans ey,ey.symm.trans ez⟩

lemma separate (hx : x ∈ ordinarySide a A) (hy : y ∈ ordinarySide a A)
    (hz : z ∈ busy a A) (e : (words ι).H x y z) : False := by
  obtain ⟨bx,rx,fx⟩ := idle.mp hx
  obtain ⟨by',ry,_⟩ := idle.mp hy
  obtain ⟨l,hz⟩ := occupied.mp hz
  rcases (member.mp hz).2 with p|⟨bz,rfl,p⟩
  · exact no_mixed bx by' p.1 e (rx.trans ry.symm)
  obtain ⟨rfl,rfl⟩ := binary_diag bx by' bz e
  exact fx p

variable (V : Global cap) (w' : Word ι → ℝ)

lemma busy_price (hw : ∀ i, 0 ≤ w' i) (a : Fin 3) (A : Rows (Ambient ι j)) :
    ∑ l : Slot ι, cost V (words ι) w' (cohort a A l) ≤ cost V (words ι) w' (busy a A) := by
  rw [← independent_price V _ (fun _ => cost_nonneg _ _ _ _)]
  exact quotient V _ _ _ _ (cohort a A) _ hw (fun l _ hi => occupied.mpr ⟨l,hi⟩)
    (fun _ _ _ _ _ _ => grouped) (fun _ => le_rfl)

lemma idle_price (hw : ∀ i, 0 ≤ w' i) (a : Fin 3) (A : Rows (Ambient ι j)) :
    ∑ i ∈ ordinarySide a A, w' i ≤ cost V (words ι) w' (ordinarySide a A) := by
  rw [← Finset.sum_coe_sort]
  apply Layer.free V (block (words ι) _) (fun i => w' i.val) (fun _ => hw _)
  intro i k l e
  obtain ⟨p,q⟩ := binary_diag (idle.mp i.property).1 (idle.mp k.property).1
    (idle.mp l.property).1 e
  exact ⟨Subtype.ext p,Subtype.ext q⟩

def pool (a : Fin 3) (A : Rows (Ambient ι j)) : Fin 2 → ℝ :=
  ![∑ l : Slot ι, cost V (words ι) w' (cohort a A l),∑ i ∈ ordinarySide a A, w' i]

lemma pool_nonneg (hw : ∀ i, 0 ≤ w' i) (a : Fin 3) (A : Rows (Ambient ι j)) (i : Fin 2) :
    0 ≤ pool V w' a A i := by
  fin_cases i
  · change 0 ≤ ∑ l : Slot ι, cost V (words ι) w' (cohort a A l)
    exact Finset.sum_nonneg fun _ _ => cost_nonneg _ _ _ _
  · exact Finset.sum_nonneg fun i _ => hw i

lemma pool_price (hw : ∀ i, 0 ≤ w' i) (a : Fin 3) (A : Rows (Ambient ι j)) :
    ordered.price V (pool V w' a A) ≤
      cost V (words ι) w' (Finset.univ.filter fun x => res x = a) := by
  let f : Fin 2 → Finset (Word ι) := ![busy a A,ordinarySide a A]
  apply quotient V _ _ ordered _ f _ hw
  · intro i x hx
    apply Finset.mem_filter.mpr ∘ And.intro (Finset.mem_univ _)
    fin_cases i
    · obtain ⟨_,hx⟩ := occupied.mp (show x ∈ busy a A from hx)
      exact (member.mp hx).1
    · exact (idle.mp (show x ∈ ordinarySide a A from hx)).2.1
  · intro i k l x y z hx hy hz e
    change S2 i k l
    fin_cases i <;> fin_cases k <;> fin_cases l <;> try (unfold S2; decide)
    · exact (separate hy hz hx (rot e)).elim
    · exact (separate hz hx hy (rot (rot e))).elim
    · exact (separate hx hy hz e).elim
  · intro i
    fin_cases i
    · exact busy_price V w' hw a A
    · exact idle_price V w' hw a A

end Shannon.Layer.Active.Chain
