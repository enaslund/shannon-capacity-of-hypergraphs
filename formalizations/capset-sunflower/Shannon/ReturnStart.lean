module

public import Shannon.ReturnRow

@[expose] public section

/-!
# Which flags join, return or wait

The first test separates flags that join a cut, flags that return
and flags that have to wait. `start` verifies the incidences of
the first two classes together with the marks. `isolated` shows
that the waiting class can be treated separately.
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {β : Type} {G : Model β}
  {L : β → Flag E} {s m : Finset β} {d : ℕ}

variable {a r : Form E} {i j k : β} {X : Flag E}

lemma uniform (h : System (d + 1) G L s) (hi : i ∈ keep L s (joins a r))
    (hj : j ∈ keep L s (joins a r)) (hk : k ∈ keep L s (joins a r)) (e : G.H i j k) :
    (front a (L i) ∧ front a (L j) ∧ front a (L k)) ∨
    ((missed a (L i) ∧ front r (L i)) ∧ (missed a (L j) ∧ front r (L j)) ∧
      (missed a (L k) ∧ front r (L k))) := by
  have f {i} (hi : i ∈ keep L s (joins a r)) :
      i ∈ keep L s (front a) ∨ i ∈ keep L s (missed a) :=
    (kept.mp hi).2.imp (fun p => kept.mpr ⟨(kept.mp hi).1, p⟩)
      (fun p => kept.mpr ⟨(kept.mp hi).1, p.1⟩)
  have g {i} (hi : i ∈ keep L s (joins a r)) (q : i ∈ keep L s (missed a)) :
      missed a (L i) ∧ front r (L i) :=
    (kept.mp hi).2.resolve_left (fun p => (kept.mp q).2
      ((show hit a (L i).1 from p).mono (h.dims (kept.mp q).1).1))
  exact (h.separate e (f hi) (f hj) (f hk)).imp
    (fun p => ⟨(kept.mp p.1).2, (kept.mp p.2.1).2, (kept.mp p.2.2).2⟩)
    (fun p => ⟨g hi p.1, g hj p.2.1, g hk p.2.2⟩)

/-- A mark missed by the first row may use the second row. -/
def ready (a r : Form E) (X : Flag E) := front a X ∨ front r X

omit [Finite E] in
lemma backup (r : Form E) (h : ¬front a X) (d : X.2 = X.1) :
    readout a r X = cut r X := by
  rw [readout, ite_eq_right h]
  exact ite_eq_left (show missed a X by unfold missed; rw [d]; exact h)

lemma base (h : Marked (d + 1) G L s m) (hm : ∀ i ∈ m, (L i).2 = (L i).1)
    (a r : Form E) :
    Marked d G (after a r L) (keep L s (joins a r)) (keep L m (ready a r)) := by
  have p : System d G (after a r L) (keep L s (joins a r)) := by
    constructor
    · intro i hi
      obtain ⟨hi, g⟩ := kept.mp hi
      have v := h.flags.dims hi
      rcases g with q | q
      · rw [after, full r q]
        exact v.after_cut q
      · rw [after, blank r v.1 q.1]
        exact v.after_cut q.2
    intro i j k hi hj hk e
    have vi := (kept.mp hi).1
    have vj := (kept.mp hj).1
    have vk := (kept.mp hk).1
    have g (a : Form E) (pi : front a (L i)) (pj : front a (L j)) (pk : front a (L k)) :=
      (h.flags.edges vi vj vk e).imp_right fun z =>
        z.imp (fun u => u.after_cut pi pj pk) (fun u => u.after_cut pi pk pj)
    unfold after
    rcases uniform h.flags hi hj hk e with ⟨x, y, z⟩ | ⟨x, y, z⟩
    · rw [full r x, full r y, full r z]
      exact g a x y z
    rw [blank r (h.flags.dims vi).1 x.1, blank r (h.flags.dims vj).1 y.1,
      blank r (h.flags.dims vk).1 z.1]
    exact g r x.2 y.2 z.2
  refine ⟨p, fun _ hi hj => h.dis (kept.mp hi).1 (kept.mp hj).1, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi, q⟩ := kept.mp hi
    by_cases u : front a (L i)
    · rw [after, full r u]
      exact rank_cut u (h.dim hi)
    rw [after, backup r u (hm i hi)]
    exact rank_cut (q.resolve_left u) (h.dim hi)
  have sub := Finset.union_subset_union (subset L s (joins a r)) (subset L m (ready a r))
  intro i j k hi hj hk e
  obtain ⟨hi, q⟩ := kept.mp hi
  refine (h.pair hi (sub hj) (sub hk) e).imp_right ?_
  rintro ⟨sj, sk, eq, g⟩
  by_cases u : front a (L i)
  · have pj : front a (L j) := by unfold front; rw [← eq]; exact u
    have pk : front a (L k) := g ▸ pj
    refine ⟨kept.mpr ⟨sj, .inl pj⟩, kept.mpr ⟨sk, .inl pk⟩, ?_, ?_⟩
    · rw [after, after, full r u, full r pj]
      exact congrArg (· ⊓ a.ker) eq
    · rw [after, after, g]
  have j₀ : j ∈ keep L s (joins a r) :=
    (Finset.mem_union.mp hj).resolve_right fun p => h.dis sj (kept.mp p).1
  have k₀ : k ∈ keep L s (joins a r) :=
    (Finset.mem_union.mp hk).resolve_right fun p => h.dis sk (kept.mp p).1
  have nj : missed a (L j) := ((kept.mp j₀).2.resolve_left
    (fun p => u (by unfold front; rw [eq]; exact p))).1
  refine ⟨j₀, k₀, ?_, ?_⟩
  · rw [after, after, backup r u (hm i hi), blank r (h.flags.dims sj).1 nj]
    exact congrArg (· ⊓ r.ker) eq
  · rw [after, after, g]

lemma start (h : Marked (d + 1) G L s m) (symm : Symm G) (hm : ∀ i ∈ m, (L i).2 = (L i).1)
    (a r : Form E) :
    Pack d G (after a r L) (keep L s (joins a r)) (keep L m (ready a r)) (keep L s (Fresh a r))
      (kind a L) (affine a L) r := by
  refine ⟨base h hm a r, symm, ?_, Finset.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · intro i j k hi hj hk e q
    rcases uniform h.flags hi hj hk e with p | p
    · exact p.2.1
    exact (p.1.1 ((show hit a (L i).1 from q).mono (h.flags.dims (kept.mp hi).1).1)).elim
  · intro i hi p
    obtain ⟨si, p⟩ := kept.mp p
    exact (Finset.mem_union.mp hi).elim (fun z => p.separate (kept.mp z).2)
      (fun z => h.dis si (kept.mp z).1)
  · intro i hi
    obtain ⟨si, p⟩ := kept.mp hi
    rw [after, p.out]
    exact (h.flags.dims si).2.1
  · intro i hi
    obtain ⟨_, p⟩ := kept.mp hi
    rw [after, p.out]
    exact p.2.2
  let D := keep L s (joins a r) ∪ keep L m (ready a r) ∪ keep L s (Fresh a r)
  have sub : D ⊆ s ∪ m := Finset.union_subset
    (Finset.union_subset_union (subset _ _ _) (subset _ _ _))
    ((subset _ _ _).trans Finset.subset_union_left)
  intro i j k hi hj hk e
  obtain ⟨si, q⟩ := kept.mp hi
  have crossed {j k} (mem : j ∈ D) (mk : k ∈ m) (e : G.H k i j) :
      Link (after a r L) (keep L s (joins a r)) (keep L s (Fresh a r))
        (kind a L) (affine a L) r i j k := by
    rcases h.pair mk (Finset.mem_union_left _ si) (sub mem) (.inl e)
      with ⟨rfl, rfl⟩ | ⟨_, sj, eq, same⟩
    · exact (h.dis si mk).elim
    have tj : Fresh a r (L j) := same ▸ q
    have miss : ¬front a (L k) := by unfold front; rw [eq]; exact q.1
    refine .tm (kept.mpr ⟨sj, tj⟩) (fun p => h.dis (kept.mp p).1 mk)
      (fun p => h.dis (kept.mp p).1 mk) ?_ ?_
    · rw [after, after, same]
    · rw [after, after, backup r miss (hm k mk), q.out]
      exact congrArg (· ⊓ r.ker) eq
  by_cases mk : k ∈ m
  · exact .inr (.inl (crossed hj mk (symm.rot (symm.rot e))))
  by_cases mj : j ∈ m
  · exact .inr (.inr (crossed hk mj (symm.swap e)))
  have mem {j} (hj : j ∈ D) (n : j ∉ m) : j ∈ s ∧ accepts a r (L j) := by
    rcases Finset.mem_union.mp hj with p | p
    · exact (kept.mp ((Finset.mem_union.mp p).resolve_right
        (fun z => n (kept.mp z).1))).imp_right .inl
    exact (kept.mp p).imp_right fun v => .inr (.inl v)
  obtain ⟨sj, pj⟩ := mem hj mj
  obtain ⟨sk, pk⟩ := mem hk mk
  have dj := h.flags.dims sj
  have dk := h.flags.dims sk
  rcases h.flags.edges si sj sk e with eq | z | z
  · exact .inl eq
  · exact .inr ((classify q dj dk pk z).imp
      (fun l => l.link q sj sk dk.1) (fun l => l.link q sk sj dj.1))
  · exact .inr ((classify q dk dj pj z).symm.imp
      (fun l => l.link q sj sk dk.1) (fun l => l.link q sk sj dj.1))

/-! ## Two charts and the flags missed by both rows -/

variable {n : ℕ}

omit [Finite E] in
lemma adjust {L' : β → Flag E} (p : Scope (some n) G L s) (eq : ∀ i ∈ s, L i = L' i) :
    Scope (some n) G L' s := by
  intro k e
  obtain ⟨g, C, K, h, w, v⟩ := p k e
  refine ⟨g, C, K, ⟨fun i hi => by rw [← eq i hi, h.upper hi], h.size,
    fun i hi => by rw [← eq i hi]; exact h.tip hi, h.cycle⟩, w, ?_⟩
  intro i j k hi hj hk r ne
  rw [← eq i hi, ← eq j hj]
  exact v hi hj hk r ne

lemma charts (h : Marked (d + 1) G L s m) (p : Scope (some n) G L s) (a r : Form E) :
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
  rintro ((q | q) | q)
  · exact p.1 ((show hit a X.1 from q).mono h)
  · exact p.2 ((show hit r X.1 from q.2).mono h)
  · exact p.1 q.2.1

lemma isolated (h : Marked (d + 1) G L s m) (hg : Symm G) (a r : Form E) :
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
    rcases Finset.mem_union.mp hj with p | p
    · exact (kept.mp p).imp_right fun y => .inr (.inr y)
    rcases Finset.mem_union.mp p with p | p
    case inr => exact (kept.mp p).imp_right fun y => .inr (.inl y)
    rcases Finset.mem_union.mp p with p | p
    · exact (kept.mp p).imp_right .inl
    rcases h.pair (kept.mp p).1 (Finset.mem_union_left _ (kept.mp hi).1) (old hk)
      (.inl (hg.swap e)) with ⟨rfl, rfl⟩ | ⟨si, _, eq, _⟩
    · exact (h.dis (kept.mp hi).1 (kept.mp p).1).elim
    have le := eq.le.trans (h.flags.dims si).1
    rcases (kept.mp p).2 with z | z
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
    rcases h.flags.edges sj si sk (hg.swap e) with z | z | z
    · exact ne z.1.symm
    · exact bad (classify tj dj dk pk z)
    · exact bad (classify tj dk dj y z).symm
  intro i j k hi hj hk e
  have ja := Finset.mem_union_right B hj
  obtain ⟨sj, pj⟩ := test hi ja hk e
  have rot := hg.swap (hg.rot (hg.rot e))
  obtain ⟨sk, pk⟩ := test hi hk ja rot
  obtain ⟨si, pi⟩ := kept.mp hi
  have yes : joins a r (L j) ∨ Fresh a r (L j) := by
    rcases Finset.mem_union.mp hj with g | g
    · exact .inl (kept.mp ((Finset.mem_union.mp g).resolve_right
        (fun y => h.dis sj (kept.mp y).1))).2
    exact .inr (kept.mp g).2
  have q := yes.resolve_right (body si pi sj sk pk e (by
    rintro rfl; exact pi.no (h.flags.dims si).1 yes))
  have l : joins a r (L k) ∨ pending a r (L k) := by
    rcases pk with y | y | y
    · exact .inl y
    · by_cases g : i = k
      · subst k; exact .inr pi
      exact (body si pi sk sj pj rot g y).elim
    · exact .inr y
  have u := h.flags
  have ordinary {z} (sz : z ∈ s) (p : joins a r (L z) ∨ pending a r (L z)) :
      z ∈ keep L s (front a) ∨ z ∈ keep L s (missed a) := by
    rcases p with (v | v) | v
    · exact .inl (kept.mpr ⟨sz, v⟩)
    · exact .inr (kept.mpr ⟨sz, v.1⟩)
    · exact .inr (kept.mpr ⟨sz, v.1⟩)
  obtain ⟨_, ay, az⟩ := (u.separate e (.inr (kept.mpr ⟨si, pi.1⟩))
    (ordinary sj (.inl q)) (ordinary sk l)).resolve_left
      (fun v => pi.1 ((show hit a (L i).1 from (kept.mp v.1).2).mono (u.dims si).1))
  have act {z} (v : z ∈ keep L s (missed a)) (z' : joins a r (L z)) : z ∈ keep L s (front r) :=
    kept.mpr ⟨(kept.mp v).1, (z'.resolve_left (fun y => (kept.mp v).2
      ((show hit a (L z).1 from y).mono (u.dims (kept.mp v).1).1))).2⟩
  have b := u.separate e (.inr (kept.mpr ⟨si, pi.2⟩)) (.inl (act ay q))
      (l.imp (act az) (fun v => kept.mpr ⟨sk, v.2⟩))
  exact b.elim (fun v => pi.2 ((show hit r (L i).1 from (kept.mp v.1).2).mono (u.dims si).1))
    (fun v => (kept.mp v.2.1).2
      ((show hit r (L j).1 from (kept.mp (act ay q)).2).mono (u.dims sj).1))

end Shannon.Layer.Active.Return
