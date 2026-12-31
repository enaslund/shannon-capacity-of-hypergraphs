module

public import Shannon.ReturnTypes

@[expose] public section

/-!
# Assembling the two cut systems and their returns
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


variable {a r : Form E} {i j k : β} {X Y Z : Flag E}


lemma uniform (h : System (d+1) G L s) (hi : i ∈ keep L s (joins a r))
    (hj : j ∈ keep L s (joins a r)) (hk : k ∈ keep L s (joins a r)) (e : G.H i j k) :
    (front a (L i) ∧ front a (L j) ∧ front a (L k)) ∨
    ((missed a (L i) ∧ front r (L i)) ∧ (missed a (L j) ∧ front r (L j)) ∧
      (missed a (L k) ∧ front r (L k))) := by
  have f {i} (hi : i ∈ keep L s (joins a r)) :
      i ∈ keep L s (front a) ∨ i ∈ keep L s (missed a) :=
    (kept.mp hi).2.imp (fun p => kept.mpr ⟨(kept.mp hi).1,p⟩)
      (fun p => kept.mpr ⟨(kept.mp hi).1,p.1⟩)
  have g {i} (hi : i ∈ keep L s (joins a r)) (q : i ∈ keep L s (missed a)) :
      missed a (L i) ∧ front r (L i) :=
    (kept.mp hi).2.resolve_left (fun p => (kept.mp q).2
      ((show hit a (L i).1 from p).mono (h.dims (kept.mp q).1).1))
  exact (h.separate e (f hi) (f hj) (f hk)).imp
    (fun p => ⟨(kept.mp p.1).2,(kept.mp p.2.1).2,(kept.mp p.2.2).2⟩)
    (fun p => ⟨g hi p.1,g hj p.2.1,g hk p.2.2⟩)

/-- A mark missed by the first row may use the second row. -/
def ready (a r : Form E) (X : Flag E) := front a X ∨ front r X

omit [Finite E] in
lemma backup (r : Form E) (h : ¬front a X) (d : X.2 = X.1) :
    readout a r X = cut r X := by
  rw [readout,ite_eq_right h]
  exact ite_eq_left (show missed a X by unfold missed; rw [d]; exact h)

lemma base (h : Marked (d+1) G L s m) (hm : ∀ i ∈ m, (L i).2 = (L i).1)
    (a r : Form E) :
    Marked d G (after a r L) (keep L s (joins a r)) (keep L m (ready a r)) := by
  have p : System d G (after a r L) (keep L s (joins a r)) := by
    constructor
    · intro i hi
      obtain ⟨hi,g⟩ := kept.mp hi
      have v := h.flags.dims hi
      rcases g with q|q
      · rw [after,full r q]
        exact v.after_cut q
      · rw [after,blank r v.1 q.1]
        exact v.after_cut q.2
    intro i j k hi hj hk e
    have vi := (kept.mp hi).1
    have vj := (kept.mp hj).1
    have vk := (kept.mp hk).1
    have g (a : Form E) (pi : front a (L i)) (pj : front a (L j)) (pk : front a (L k)) :=
      (h.flags.edges vi vj vk e).imp_right fun z =>
        z.imp (fun u => u.after_cut pi pj pk) (fun u => u.after_cut pi pk pj)
    unfold after
    rcases uniform h.flags hi hj hk e with ⟨x,y,z⟩|⟨x,y,z⟩
    · rw [full r x,full r y,full r z]
      exact g a x y z
    rw [blank r (h.flags.dims vi).1 x.1,blank r (h.flags.dims vj).1 y.1,
      blank r (h.flags.dims vk).1 z.1]
    exact g r x.2 y.2 z.2
  refine ⟨p,fun _ hi hj => h.dis (kept.mp hi).1 (kept.mp hj).1,?_,?_⟩
  · intro i hi
    obtain ⟨hi,q⟩ := kept.mp hi
    by_cases u : front a (L i)
    · rw [after,full r u]
      exact rank_cut u (h.dim hi)
    rw [after,backup r u (hm i hi)]
    exact rank_cut (q.resolve_left u) (h.dim hi)
  have sub := Finset.union_subset_union (subset L s (joins a r)) (subset L m (ready a r))
  intro i j k hi hj hk e
  obtain ⟨hi,q⟩ := kept.mp hi
  refine (h.pair hi (sub hj) (sub hk) e).imp_right ?_
  rintro ⟨sj,sk,eq,g⟩
  by_cases u : front a (L i)
  · have pj : front a (L j) := by unfold front; rw [← eq]; exact u
    have pk : front a (L k) := g ▸ pj
    refine ⟨kept.mpr ⟨sj,.inl pj⟩,kept.mpr ⟨sk,.inl pk⟩,?_,?_⟩
    · rw [after,after,full r u,full r pj]
      exact congrArg (· ⊓ a.ker) eq
    · rw [after,after,g]
  have j₀ : j ∈ keep L s (joins a r) :=
    (Finset.mem_union.mp hj).resolve_right fun p => h.dis sj (kept.mp p).1
  have k₀ : k ∈ keep L s (joins a r) :=
    (Finset.mem_union.mp hk).resolve_right fun p => h.dis sk (kept.mp p).1
  have nj : missed a (L j) := ((kept.mp j₀).2.resolve_left
    (fun p => u (by unfold front; rw [eq]; exact p))).1
  refine ⟨j₀,k₀,?_,?_⟩
  · rw [after,after,backup r u (hm i hi),blank r (h.flags.dims sj).1 nj]
    exact congrArg (· ⊓ r.ker) eq
  · rw [after,after,g]

lemma start (h : Marked (d+1) G L s m) (symm : Symm G) (hm : ∀ i ∈ m, (L i).2 = (L i).1)
    (a r : Form E) :
    Pack d G (after a r L) (keep L s (joins a r)) (keep L m (ready a r)) (keep L s (Fresh a r))
      (kind a L) (affine a L) r := by
  refine ⟨base h hm a r,symm,?_,Finset.disjoint_left.mpr ?_,?_,?_,?_⟩
  · intro i j k hi hj hk e q
    rcases uniform h.flags hi hj hk e with p|p
    · exact p.2.1
    exact (p.1.1 ((show hit a (L i).1 from q).mono (h.flags.dims (kept.mp hi).1).1)).elim
  · intro i hi p
    obtain ⟨si,p⟩ := kept.mp p
    exact (Finset.mem_union.mp hi).elim (fun z => p.separate (kept.mp z).2)
      (fun z => h.dis si (kept.mp z).1)
  · intro i hi
    obtain ⟨si,p⟩ := kept.mp hi
    rw [after,p.out]
    exact (h.flags.dims si).2.1
  · intro i hi
    obtain ⟨_,p⟩ := kept.mp hi
    rw [after,p.out]
    exact p.2.2
  let D := keep L s (joins a r) ∪ keep L m (ready a r) ∪ keep L s (Fresh a r)
  have sub : D ⊆ s ∪ m := Finset.union_subset
    (Finset.union_subset_union (subset _ _ _) (subset _ _ _))
    ((subset _ _ _).trans Finset.subset_union_left)
  intro i j k hi hj hk e
  obtain ⟨si,q⟩ := kept.mp hi
  have crossed {j k} (mem : j ∈ D) (mk : k ∈ m) (e : G.H k i j) :
      Link (after a r L) (keep L s (joins a r)) (keep L s (Fresh a r))
        (kind a L) (affine a L) r i j k := by
    rcases h.pair mk (Finset.mem_union_left _ si) (sub mem) (.inl e)
      with ⟨rfl,rfl⟩|⟨_,sj,eq,same⟩
    · exact (h.dis si mk).elim
    have tj : Fresh a r (L j) := same ▸ q
    have miss : ¬front a (L k) := by unfold front; rw [eq]; exact q.1
    refine .tm (kept.mpr ⟨sj,tj⟩) (fun p => h.dis (kept.mp p).1 mk)
      (fun p => h.dis (kept.mp p).1 mk) ?_ ?_
    · rw [after,after,same]
    · rw [after,after,backup r miss (hm k mk),q.out]
      exact congrArg (· ⊓ r.ker) eq
  by_cases mk : k ∈ m
  · exact .inr (.inl (crossed hj mk (symm.rot (symm.rot e))))
  by_cases mj : j ∈ m
  · exact .inr (.inr (crossed hk mj (symm.swap e)))
  have mem {j} (hj : j ∈ D) (n : j ∉ m) : j ∈ s ∧ accepts a r (L j) := by
    rcases Finset.mem_union.mp hj with p|p
    · exact (kept.mp ((Finset.mem_union.mp p).resolve_right
        (fun z => n (kept.mp z).1))).imp_right .inl
    exact (kept.mp p).imp_right fun v => .inr (.inl v)
  obtain ⟨sj,pj⟩ := mem hj mj
  obtain ⟨sk,pk⟩ := mem hk mk
  have dj := h.flags.dims sj
  have dk := h.flags.dims sk
  rcases h.flags.edges si sj sk e with eq|z|z
  · exact .inl eq
  · exact .inr ((classify q dj dk pk z).imp
      (fun l => l.link q sj sk dk.1) (fun l => l.link q sk sj dj.1))
  · exact .inr ((classify q dk dj pj z).symm.imp
      (fun l => l.link q sj sk dk.1) (fun l => l.link q sk sj dj.1))

end Shannon.Layer.Active.Return
