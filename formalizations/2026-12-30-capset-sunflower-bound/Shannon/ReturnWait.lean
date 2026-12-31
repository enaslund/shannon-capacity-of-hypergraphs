module

public import Shannon.ReturnStart

@[expose] public section

/-!
# Two charts and the flags missed by both rows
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


omit [Finite E] in
lemma adjust {L' : β → Flag E} (p : Scope (some n) G L s) (eq : ∀ i ∈ s, L i = L' i) :
    Scope (some n) G L' s := by
  intro k e
  obtain ⟨g,C,K,h,w,v⟩ := p k e
  refine ⟨g,C,K,⟨fun i hi => by rw [← eq i hi,h.upper hi],h.size,h.next⟩,w,?_⟩
  intro i j k hi hj hk r ne
  rw [← eq i hi,← eq j hj]
  exact v hi hj hk r ne

lemma charts (h : Marked (d+1) G L s m) (p : Scope (some n) G L s) (a r : Form E) :
    Charts n G (after a r L) (keep L s (joins a r)) (kind a L) := by
  constructor
  · refine adjust (p.front h.flags a ((Finset.filter_subset _ _).trans (subset _ _ _))
      (fun _ hi => (Finset.mem_filter.mp hi).2)) ?_
    exact fun _ hi => (full r (show front a _ from (Finset.mem_filter.mp hi).2)).symm
  · have ok {i} (hi : i ∈ (keep L s (joins a r)).filter (fun i => ¬kind a L i)) :
        missed a (L i) ∧ front r (L i) :=
      (kept.mp (Finset.mem_filter.mp hi).1).2.resolve_left (Finset.mem_filter.mp hi).2
    refine adjust (p.front h.flags r ((Finset.filter_subset _ _).trans (subset _ _ _))
      (fun _ hi => (ok hi).2)) ?_
    exact fun _ hi =>
      (blank r (h.flags.dims (kept.mp (Finset.mem_filter.mp hi).1).1).1 (ok hi).1).symm

omit [Finite E] in
lemma pending.no (p : pending a r X) (h : X.1 ≤ X.2) : ¬(joins a r X ∨ Fresh a r X) := by
  rintro ((q|q)|q)
  · exact p.1 ((show hit a X.1 from q).mono h)
  · exact p.2 ((show hit r X.1 from q.2).mono h)
  · exact p.1 q.2.1

lemma isolated (h : Marked (d+1) G L s m) (hg : Symm G) (a r : Form E) :
    let B := keep L s (pending a r)
    let A := keep L s (joins a r) ∪ keep L m (ready a r) ∪ keep L s (Fresh a r)
    Apart G B A (B ∪ A) := by
  intro B A
  have old : B ∪ A ⊆ s ∪ m := Finset.union_subset
    ((subset _ _ _).trans Finset.subset_union_left)
    (Finset.union_subset (Finset.union_subset_union (subset _ _ _) (subset _ _ _))
      ((subset _ _ _).trans Finset.subset_union_left))
  have test {i j k} (hi : i ∈ B) (hj : j ∈ B ∪ A) (hk : k ∈ B ∪ A) (e : G.H i j k) :
      j ∈ s ∧ accepts a r (L j) := by
    rcases Finset.mem_union.mp hj with p|p
    · exact (kept.mp p).imp_right fun y => .inr (.inr y)
    rcases Finset.mem_union.mp p with p|p
    case inr => exact (kept.mp p).imp_right fun y => .inr (.inl y)
    rcases Finset.mem_union.mp p with p|p
    · exact (kept.mp p).imp_right .inl
    rcases h.pair (kept.mp p).1 (Finset.mem_union_left _ (kept.mp hi).1) (old hk)
      (.inl (hg.swap e)) with ⟨rfl,rfl⟩|⟨si,_,eq,_⟩
    · exact (h.dis (kept.mp hi).1 (kept.mp p).1).elim
    have le := eq.le.trans (h.flags.dims si).1
    rcases (kept.mp p).2 with z|z
    · exact ((kept.mp hi).2.1 ((show hit a _ from z).mono le)).elim
    · exact ((kept.mp hi).2.2 ((show hit r _ from z).mono le)).elim
  have body {i j k} (si : i ∈ s) (pi : pending a r (L i))
      (sj : j ∈ s) (sk : k ∈ s) (pk : accepts a r (L k))
      (e : G.H i j k) : i ≠ j → ¬Fresh a r (L j) := by
    intro ne tj
    have no := pi.no (h.flags.dims si).1
    have dj := h.flags.dims si
    have dk := h.flags.dims sk
    have y : accepts a r (L i) := .inr (.inr pi)
    have bad (q : Cross a r (L j) (L i) (L k) ∨ Cross a r (L j) (L k) (L i)) :=
      q.elim (fun l => no l.status.1) (fun l => no (.inl l.status.2))
    rcases h.flags.edges sj si sk (hg.swap e) with z|z|z
    · exact ne z.1.symm
    · exact bad (classify tj dj dk pk z)
    · exact bad (classify tj dk dj y z).symm
  intro i j k hi hj hk e
  have ja := Finset.mem_union_right B hj
  obtain ⟨sj,pj⟩ := test hi ja hk e
  have rot := hg.swap (hg.rot (hg.rot e))
  obtain ⟨sk,pk⟩ := test hi hk ja rot
  obtain ⟨si,pi⟩ := kept.mp hi
  have yes : joins a r (L j) ∨ Fresh a r (L j) := by
    rcases Finset.mem_union.mp hj with g|g
    · exact .inl (kept.mp ((Finset.mem_union.mp g).resolve_right
        (fun y => h.dis sj (kept.mp y).1))).2
    exact .inr (kept.mp g).2
  have q := yes.resolve_right (body si pi sj sk pk e (by
    rintro rfl; exact pi.no (h.flags.dims si).1 yes))
  have l : joins a r (L k) ∨ pending a r (L k) := by
    rcases pk with y|y|y
    · exact .inl y
    · by_cases g : i=k
      · subst k; exact .inr pi
      exact (body si pi sk sj pj rot g y).elim
    · exact .inr y
  have u := h.flags
  have ordinary {z} (sz : z ∈ s) (p : joins a r (L z) ∨ pending a r (L z)) :
      z ∈ keep L s (front a) ∨ z ∈ keep L s (missed a) := by
    rcases p with (v|v)|v
    · exact .inl (kept.mpr ⟨sz,v⟩)
    · exact .inr (kept.mpr ⟨sz,v.1⟩)
    · exact .inr (kept.mpr ⟨sz,v.1⟩)
  obtain ⟨_,ay,az⟩ := (u.separate e (.inr (kept.mpr ⟨si,pi.1⟩))
    (ordinary sj (.inl q)) (ordinary sk l)).resolve_left
      (fun v => pi.1 ((show hit a (L i).1 from (kept.mp v.1).2).mono (u.dims si).1))
  have act {z} (v : z ∈ keep L s (missed a)) (z' : joins a r (L z)) : z ∈ keep L s (front r) :=
    kept.mpr ⟨(kept.mp v).1,(z'.resolve_left (fun y => (kept.mp v).2
      ((show hit a (L z).1 from y).mono (u.dims (kept.mp v).1).1))).2⟩
  have b := u.separate e (.inr (kept.mpr ⟨si,pi.2⟩)) (.inl (act ay q))
      (l.imp (act az) (fun v => kept.mpr ⟨sk,v.2⟩))
  exact b.elim (fun v => pi.2 ((show hit r (L i).1 from (kept.mp v.1).2).mono (u.dims si).1))
    (fun v => (kept.mp v.2.1).2
      ((show hit r (L j).1 from (kept.mp (act ay q)).2).mono (u.dims sj).1))

end Shannon.Layer.Active.Return
