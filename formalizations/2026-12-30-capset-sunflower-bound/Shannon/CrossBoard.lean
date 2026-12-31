module

public import Shannon.CrossMask

@[expose] public section

/-!
# The two branches and their physical ordered coordinate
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


variable {A : Rows (Ambient ι j)} {w : Word ι → ℝ}


/-- The bit 0 of the auxiliary ordered pair may be used by these
binary words in the singleton branch. -/
def idle (A : Rows (Ambient ι j)) (x : Word ι) :=
  binary x ∧ ¬shadow (down x).val A (chart j x)

def doubleTip (A : Rows (Ambient ι j)) (x : Word ι) :=
  twice x ∧ firm (rank x) A (chart j x)

def used (A : Rows (Ambient ι j)) (x : Word ι) :=
  single x → ∃ P, route P ((up x).val+2) A (chart j x)

def zone (a : Fin 3) (A : Rows (Ambient ι j)) (n : ℕ) :=
  (window a A n).filter (used A)

def quiet (a : Fin 3) (A : Rows (Ambient ι j)) :=
  Finset.univ.filter fun x => res x = a ∧ (binary x ∨ doubleTip A x)

lemma in_quiet : x ∈ quiet a A ↔ res x = a ∧ (binary x ∨ doubleTip A x) := by simp [quiet]

lemma in_zone : x ∈ zone a A 0 → res x = a ∧
    ((binary x ∧ shadow (down x).val A (chart j x)) ∨
      (single x ∧ ∃ P, route P ((up x).val+2) A (chart j x))) := by
  intro h
  obtain ⟨e,p⟩ := Finset.mem_filter.mp h
  refine ⟨(win.mp e).1,?_⟩
  rcases (win.mp e).2 with ⟨hx,_⟩ | ⟨hx,_,q⟩
  · exact .inr ⟨hx,p hx⟩
  exact .inl ⟨hx,shadow.pick q⟩

lemma idle.conflict (p : idle A y) (q : x ∈ quiet a A) (r : z ∈ zone a A 0)
    (hy : res y = a) (e : (words ι).H x y z) : False := by
  obtain ⟨by',no⟩ := p
  obtain ⟨rx,hx⟩ := in_quiet.mp q
  rcases hx with bx|⟨tx,hx⟩
  · rcases (in_zone r).2 with ⟨bz,m⟩|⟨sz,_⟩
    · exact no ((binary_diag bx by' bz e).2.symm ▸ m)
    exact no_mixed bx by' sz e (rx.trans hy.symm)
  apply no
  have loss := qualify.missed hx.2
  rcases (in_zone r).2 with ⟨bz,_⟩|⟨sz,P,pr⟩
  · obtain ⟨c,d⟩ := ends tx by' bz e (rx.trans hy.symm)
    rw [c]
    exact loss.down (contained d j)
  obtain ⟨c,h⟩ := joint tx by' sz e (rx.trans hy.symm)
  rw [c]
  rcases h with d|⟨d,m⟩
  · exact loss.down (contained d j)
  have eq : (up z).val = rank x := (congrArg Finset.card d).trans (supp tx)
  rw [eq] at pr
  have le : (chart j z).1 ≤ (chart j z).2 := by
    intro v hv i hi
    apply hv
    intro c
    apply hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [(Finset.mem_filter.mp c).2]; decide⟩
  exact (qualify.neighbor hx.2 (same d j).symm le pr).down (contained m j)

def letters (A : Rows (Ambient ι j)) (x : Word ι) : Finset (Fin 2) :=
  if idle A x then Finset.univ else {1}

def light (a : Fin 3) (A : Rows (Ambient ι j)) :=
  Finset.univ.filter fun x : Word ι × Fin 2 => x.1 ∈ quiet a A ∧ x.2 ∈ letters A x.1

def rights (A : Rows (Ambient ι j)) (z : Word ι) : Finset (Fin 2) :=
  if single z ∧ ¬guarded A z then Finset.univ else {0}

def heavy (a : Fin 3) (A : Rows (Ambient ι j)) :=
  Finset.univ.filter fun z : Word ι × Fin 2 => z.1 ∈ zone a A 0 ∧ z.2 ∈ rights A z.1

lemma locked (ex : x ∈ quiet a A) (ey : y ∈ quiet a A) (ez : z ∈ zone a A 0)
    (e : (words ι).H x y z) : rights A z = {0} := by
  apply ite_eq_right
  rintro ⟨sz,hz⟩
  obtain ⟨rx,hx⟩ := in_quiet.mp ex
  obtain ⟨ry,hy⟩ := in_quiet.mp ey
  obtain ⟨rz,z'⟩ := in_zone ez
  obtain ⟨_,P,u⟩ := z'.resolve_left fun h => clash h.1 sz
  rcases hx with bx|⟨tx,px⟩ <;> rcases hy with by'|⟨ty,py⟩
  · exact no_mixed bx by' sz e (rx.trans ry.symm)
  · exact hz (one_pair ty bx sz (swap e) (ry.trans rx.symm) (ry.trans rz.symm) py u)
  · exact hz (one_pair tx by' sz e (rx.trans ry.symm) (rx.trans rz.symm) px u)
  rcases le_total (rank y) (rank x) with h|h
  · exact hz (double_pair tx ty sz e (rx.trans ry.symm) (rx.trans rz.symm) px py h)
  exact hz (double_pair ty tx sz (swap e) (ry.trans rx.symm) (ry.trans rz.symm) py px h)

lemma avoid : Apart (times (words ι) ordered) (light a A) (light a A) (heavy a A) := by
  rintro ⟨x,i⟩ ⟨y,k⟩ ⟨z,u⟩ hx hy hz ⟨e,f⟩
  obtain ⟨ex,ti⟩ : x ∈ quiet a A ∧ i ∈ letters A x := (Finset.mem_filter.mp hx).2
  obtain ⟨ey,tk⟩ : y ∈ quiet a A ∧ k ∈ letters A y := (Finset.mem_filter.mp hy).2
  obtain ⟨ez,tu⟩ : z ∈ zone a A 0 ∧ u ∈ rights A z := (Finset.mem_filter.mp hz).2
  rw [locked ex ey ez e] at tu
  have nx : ¬idle A x := fun h => h.conflict ey ez (in_quiet.mp ex).1 (swap e)
  have ny : ¬idle A y := fun h => h.conflict ex ez (in_quiet.mp ey).1 e
  simp [letters,nx] at ti
  simp [letters,ny] at tk
  change S2 i k u at f
  rw [ti,tk,Finset.mem_singleton.mp tu] at f
  exact (by unfold S2; decide : ¬S2 1 1 0) f

variable {P Q : Test (Ambient ι j)}

lemma zone_incl (h : ∀ B X, Q B X → allowed B X) : group a A n P Q ⊆ zone a A n := by
  intro x hx
  refine Finset.mem_filter.mpr ⟨incl h hx,fun s => ?_⟩
  rcases (Twin.mem.mp hx).2 with ⟨_,e,p⟩ | ⟨b,_⟩
  · exact ⟨late P,by rw [e]; exact p⟩
  exact (clash b s).elim

lemma zone_reward (V : Global cap) (hw : ∀ i, 0 ≤ w i) :
    reward V w a A n ≤
      cost V (words ι) w (zone a A n) - cost V (words ι) w (zone a A (n+1)) := by
  have sub : zone a A (n+1) ⊆ window a A (n+1) := Finset.filter_subset _ _
  have sf (d : ℕ) : FitsTest a A n d (zone a A (n+1)) := fun _ h => suffix (sub h)
  have inc : zone a A (n+1) ⊆ zone a A n := Finset.filter_subset_filter _ roll
  refine le_sub_iff_add_le'.mpr (Tags.nested V ⟨fun p => rot p,fun p => swap p⟩ hw
    (disjoint.mono_left sub) (disjoint.mono_left sub) ?_ ?_ ?_ ?_)
  · intro x y z hx hy hz e
    exact crossing (((sf 1).unite (fits pass_two (fun _ _ h => h.2))).unite
      (fits (pass 1 le_rfl) (fun _ _ h => h)))
      (fits (pass 0 (by decide)) (fun _ _ h => h)) (.inr ⟨rfl,rfl⟩) (sub hx) hy hz e
  · intro x y z hx hy hz e
    exact crossing ((sf 0).unite (fits pass_two (fun _ _ h => h.1)))
      (fits (pass 1 le_rfl) (fun _ _ h => h)) (.inl ⟨rfl,rfl⟩) (sub hx) hy hz e
  · intro x y z hx hy hz e
    exact crossing ((sf 0).unite (fits pass_two (fun _ _ h => h.1)))
      (fits pass_two (fun _ _ h => h.2)) (.inl ⟨rfl,rfl⟩) (sub hx) hy hz e
  · exact Finset.union_subset (Finset.union_subset (Finset.union_subset inc
      (zone_incl pass_two)) (zone_incl (pass 1 le_rfl))) (zone_incl (pass 0 (by decide)))

lemma full_reward (V : Global cap) (hw : ∀ i, 0 ≤ w i) :
    ∑ l : Slot ι, reward V w a A l.val ≤ cost V (words ι) w (zone a A 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => reward V w a A i)]
  refine (Finset.sum_le_sum fun _ _ => zone_reward V hw).trans ?_
  rw [Finset.sum_range_sub' (fun i => cost V (words ι) w (zone a A i))]
  exact sub_le_self _ (cost_nonneg _ _ _ _)

end Shannon.Layer.Active.Chain.Cross
