module

public import Shannon.ReturnPack

@[expose] public section

/-!
# A signed quotient with returning flags

Split the active flags according to the two cuts. The quotient
must also describe the triples through a returning flag. We check
the two classes separately and combine them in `Pack.project`.
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {β : Type} {G : Model β}
  {L : β → Flag E} {s m t : Finset β} {w : β → ℝ} {d : ℕ}

variable {a b r : Form E} {x : β → Prop} {f : β → E} {c y z u : Finset β}

lemma Pack.split (V : Global cap) (h : Pack d G L s m t x f r) (hw : ∀ i, 0 ≤ w i)
    (hc : c ⊆ s) (hy : y ⊆ s) (hz : z ⊆ m) (hu : u ⊆ t)
    (separate : Separated L c y)
    (sep : ∀ ⦃i j⦄, i ∈ c → j ∈ z → (L i).1 ≠ (L j).1)
    (extra : ∀ ⦃i j k⦄, i ∈ u → Link L s t x f r i j k →
      (j ∈ c → k ∈ c ∨ k ∈ y → False) ∧
      (k ∈ c → j ∈ c ∨ j ∈ y ∨ j ∈ u → False)) :
    cost V G w c + cost V G w (y ∪ z ∪ u) ≤ cost V G w (c ∪ (y ∪ z ∪ u)) := by
  obtain ⟨dis, no⟩ := separate
  let D := c ∪ (y ∪ z ∪ u)
  have d : D ⊆ s ∪ m ∪ t :=
    Finset.union_subset (hc.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (Finset.union_subset_union (Finset.union_subset_union hy hz) hu)
  have f₁ {i} (hi : i ∈ D) (si : i ∈ s) : i ∈ c ∨ i ∈ y := by
    rcases Finset.mem_union.mp hi with p | p
    · exact .inl p
    exact .inr ((Finset.mem_union.mp ((Finset.mem_union.mp p).resolve_right
      (fun q => Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ si) (hu q)))).resolve_right
      fun q => h.base.dis si (hz q))
  have f₂ {i} (hi : i ∈ D) (ti : i ∈ t) : i ∈ u := by
    have ne := fun p => Finset.disjoint_left.mp h.dis p ti
    exact (Finset.mem_union.mp ((Finset.mem_union.mp hi).resolve_left
      (fun p => ne (Finset.mem_union_left _ (hc p))))).resolve_left fun p =>
        ne (Finset.union_subset_union hy hz p)
  have ext {i j k} (hi : i ∈ u) (hj : j ∈ D) (hk : k ∈ D) (e : G.H i j k) :
      j ∈ c → False := by
    intro q
    rcases h.edge (hu hi) (d hj) (d hk) e with ⟨rfl, rfl⟩ | p | p
    · exact Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ (hc q)) (hu hi)
    · apply (extra hi p).1 q
      cases p with
      | tm tj => exact (Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ (hc q)) tj).elim
      | _ => apply f₁ hk; assumption
    · apply (extra hi p).2 q
      cases p with
      | xx sk | xz sk => exact (f₁ hk sk).imp_right .inl
      | tz tk | tm tk => exact .inr (.inr (f₂ hk tk))
  have internal {i j k} (hi : i ∈ c) (hj : j ∈ z) (hk : k ∈ s ∪ m)
      (e : G.H i j k) : False := by
    rcases h.base.pair (hz hj) (Finset.mem_union_left _ (hc hi)) hk (.inl (h.symm.swap e))
      with ⟨rfl, rfl⟩ | ⟨_, _, eq, _⟩
    · exact h.base.dis (hc hi) (hz hj)
    exact sep hi hj eq.symm
  have mixed {i j k} (hi : i ∈ c) (hj : j ∈ y ∪ z ∪ u) (hk : k ∈ D) (e : G.H i j k) :
      False := by
    have ci : i ∈ D := Finset.mem_union_left _ hi
    have cj : j ∈ D := Finset.mem_union_right _ hj
    have rot := h.symm.rot (h.symm.rot e)
    rcases Finset.mem_union.mp (d hk) with nk | tk
    case inr => exact ext (f₂ hk tk) ci cj rot hi
    rcases Finset.mem_union.mp hj with p | p
    case inr => exact ext p ci hk (h.symm.swap e) hi
    rcases Finset.mem_union.mp p with pj | zj
    case inr => exact internal hi zj nk e
    rcases Finset.mem_union.mp nk with sk | mk
    case inr =>
      have zk : k ∈ z := by
        rcases Finset.mem_union.mp hk with y | y
        · exact (h.base.dis (hc y) mk).elim
        rcases Finset.mem_union.mp y with y | y
        · exact (Finset.mem_union.mp y).resolve_left fun v => h.base.dis (hy v) mk
        exact (Finset.disjoint_left.mp h.dis (Finset.mem_union_right _ mk) (hu y)).elim
      exact internal hi zk (Finset.mem_union_left _ (hy pj)) (h.symm.swap rot)
    rcases h.base.flags.edges (hc hi) (hy pj) sk e with ⟨rfl, rfl⟩ | q | q
    · exact dis hi pj
    · exact no hi pj (f₁ hk sk) q
    rcases f₁ hk sk with v | v
    · exact no v pj (.inl hi) q.rotate
    · exact no hi v (.inr pj) q
  exact sum_cost V hw Finset.subset_union_left Finset.subset_union_right h.symm
    (fun _ _ _ hi hj hk e => mixed hj hk (Finset.mem_union_left _ hi) (h.symm.rot e))
    (fun _ _ _ hi hj hk e => mixed hk hi (Finset.mem_union_right _ hj) (h.symm.rot (h.symm.rot e)))

section
variable (r a b : Form E) (χ : Space E → Prop)

def run (r a b : Form E) (X : Flag E) := Ride r a b X.1

def rise (V : Global cap) (G : Model β) (w : β → ℝ) (L : β → Flag E)
    (s m t : Finset β) (r a b : Form E) (χ : Space E → Prop) :=
  cost V G w (highPiece L s m a b ∪ keep L t (run r a b)) +
    cost V G w (keep L s (Low a b χ))

lemma Pack.arm (V : Global cap) (h : Pack d G L s m t x f r) (hw : ∀ i, 0 ≤ w i) :
    rise V G w L s m t r a b χ ≤
      cost V G w (placed L s m a b χ 1 ∪ keep L t (run r a b)) := by
  rw [rise, add_comm]
  refine (h.split V hw (subset _ _ _) (subset _ _ _) (subset _ _ _) (subset _ _ _)
    (h.base.flags.arm_separated a b χ) ?_ ?_).trans (cost_mono _ _ _ ?_)
  · intro i j hi hj eq
    have ha : hit a (L i).1 := eq.symm ▸ (kept.mp hj).2.1
    exact (kept.mp hi).2.1 (ha.mono (h.base.flags.dims (kept.mp hi).1).1)
  · intro i j k hi p
    have v : Ride r a b (L i).1 := (kept.mp hi).2
    have low {i} (q : i ∈ keep L s (Low a b χ)) : Low a b χ (L i) := (kept.mp q).2
    have arm {i} (q : i ∈ keep L s (Low a b χ) ∨ i ∈ keep L s (High a b)) :
        Arm a b χ (L i) := q.symm.imp (fun e => (kept.mp e).2) (fun e => (kept.mp e).2)
    have out {i} (si : i ∈ s) (q : i ∈ keep L t (run r a b)) :=
      Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ si) (kept.mp q).1
    cases p with
    | xx sj sk _ _ e u =>
      have y : hit a (L k).2 := u.symm ▸ v.1.mono inf_le_left
      refine ⟨fun q z => ?_, fun q _ => (low q).1 y⟩
      have w := (arm z).resolve_right (fun w => w.1 y)
      exact (low q).1 ((show hit a (L j).1 from e.symm ▸ w.1).mono (h.base.flags.dims sj).1)
    | xz sj sk _ _ p =>
      refine ⟨fun q z => ?_, fun q z => ?_⟩
      · exact (low q).1 ((p.arm v (.inr (low q)) (arm z)).1.1.mono (h.base.flags.dims sj).1)
      · have f := arm (z.imp_right (fun g => g.resolve_right (out sj)))
        exact (low q).1 ((p.arm v f (.inr (low q))).2.1.mono (h.base.flags.dims sk).1)
    | tz tj sk _ _ e =>
      exact ⟨fun q _ => Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ (kept.mp q).1) tj,
        fun q _ => (low q).1 ((show hit a (L k).1 from e.symm ▸ v.1).mono (h.base.flags.dims sk).1)⟩
    | tm tj sk =>
      exact ⟨fun q _ => Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ (kept.mp q).1) tj,
        fun q _ => sk (kept.mp q).1⟩
  · intro i hi
    simp only [placed, Finset.mem_union, kept] at hi ⊢
    rcases hi with ⟨p, q⟩ | ((⟨p, q⟩ | p) | p)
    · exact .inl (.inl ⟨p, .inr q, by simp⟩)
    · exact .inl (.inl ⟨p, .inl q, by simp⟩)
    · exact .inl (.inr p)
    · exact .inr p

end

/-! ## The signed quotient including the new letters -/

variable {χ : Space E → Prop} {i j k : Fin 3} {X Y : Flag E} {K : Space E}

def ticket (r a b : Form E) (i : Fin 3) (X : Flag E) : Prop :=
  (i = 1 ∧ Ride r a b X.1) ∨ (i = 2 ∧ Ride r b a X.1)

def box (L : β → Flag E) (s m t : Finset β) (r a b : Form E) (χ : Space E → Prop)
    (i : Fin 3) := placed L s m a b χ i ∪ keep L t (ticket r a b i)

omit [Finite E] in
lemma ticket.positive (g : ticket r a b i X) : i ≠ 0 := by
  rcases g with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide

lemma ticket.seen (g : ticket r a b i X) (u : Dims d Y) (l : Y.1 ≤ X.1)
    (dk : Module.finrank F X.1 = d + 1) : ¬Core a b Y := by
  rcases g with ⟨_, p⟩ | ⟨_, p⟩
  · exact p.seen u l dk
  · exact fun h => p.seen u l dk h.swap

omit [Finite E] in
lemma ticket.last (g : ticket r a b i X) (e : Y.1 = X.1 ⊓ r.ker) : ¬Core a b Y := by
  rcases g with ⟨_, p⟩ | ⟨_, p⟩
  · exact fun h => h.1 (e.symm ▸ p.1)
  · exact fun h => h.2.1 (e.symm ▸ p.1)

lemma Side.force (p : Side r K X Y) (dx : Dims d X) (dk : Module.finrank F K = d + 1)
    (t : ticket r a b i (K, K)) (g : Core a b Y) (v : Read a b χ j X) :
    j = i ∧ χ Y.1 := by
  have h (a b : Form E) (q : Ride r a b K) (g : Core a b Y) (hx : hit (a + b) X.2) :
      ¬ Core a b X ∧ ¬ Arm b a χ X ∧ (Arm a b χ X → χ Y.1) := by
    obtain ⟨ha, hb, e⟩ := p.core dx dk q hx g
    refine ⟨fun u => u.2.1 hb, fun u => u.elim (fun w => ha (w.2.mono inf_le_left))
      (fun w => w.1 (hb.mono dx.1)), fun u => ?_⟩
    rw [e]
    exact (u.resolve_left fun w => ha (w.1.mono dx.1)).2.2
  have hit' := v.active dx.1
  rcases t with ⟨rfl, q⟩ | ⟨rfl, q⟩
  · obtain ⟨n, s, f⟩ := h a b q g hit'
    fin_cases j
    · exact (n v).elim
    · exact ⟨rfl, f v⟩
    · exact (s v).elim
  · obtain ⟨n, s, f⟩ := h b a q g.swap (by rwa [add_comm])
    fin_cases j
    · exact (n (Core.swap v)).elim
    · exact (s v).elim
    · exact ⟨rfl, f v⟩

lemma Pack.project (h : Pack d G L s m t x f r) {u v z : β}
    (hu : u ∈ box L s m t r a b χ i) (hv : v ∈ box L s m t r a b χ j)
    (hz : z ∈ box L s m t r a b χ k) (e : G.H u v z) : Ak 2 i j k := by
  have old (l : Fin 3) : placed L s m a b χ l ⊆ s ∪ m :=
    Finset.union_subset_union (subset _ _ _) (subset _ _ _)
  have mem (l : Fin 3) : box L s m t r a b χ l ⊆ s ∪ m ∪ t :=
    Finset.union_subset_union (old l) (subset _ _ _)
  have flag {l : Fin 3} {y : β} (u : y ∈ box L s m t r a b χ l) (y' : y ∈ s) :
      Read a b χ l (L y) := by
    rcases Finset.mem_union.mp u with p | p
    · exact (kept.mp ((Finset.mem_union.mp p).resolve_right
        fun w => h.base.dis y' (kept.mp w).1)).2.1
    exact (Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ y') (kept.mp p).1).elim
  have pos {l : Fin 3} {y : β} (u : y ∈ box L s m t r a b χ l) (y' : y ∈ t) : l ≠ 0 :=
    ticket.positive (kept.mp ((Finset.mem_union.mp u).resolve_left
      (fun w => Finset.disjoint_left.mp h.dis (old l w) y'))).2
  have code {i j k : Fin 3} {u v z : β} (p : u ∈ t) (q : ticket r a b i (L u))
      (hv : v ∈ box L s m t r a b χ j) (hz : z ∈ box L s m t r a b χ k)
      (l : Link L s t x f r u v z) : Ak 2 i j k := by
    have dk := h.dim p
    have dim := fun y (hy : y ∈ s) => h.base.flags.dims hy
    cases l with
    | xx sv sz _ _ lo up =>
      have inc : (L z).1 ≤ (L u).1 := (dim z sz).1.trans up.le
      refine .inr (.inl ⟨q.positive, ?_, ?_⟩)
      · rintro rfl
        exact q.seen (dim v sv) (lo.le.trans inc) dk (flag hv sv)
      · rintro rfl
        exact q.seen (dim z sz) inc dk (flag hz sz)
    | xz sv sz _ _ l =>
      by_cases hk : k = 0
      · subst k
        exact .inr (.inr (.inr (.inr ⟨rfl,
          (l.force (dim v sv) dk q (flag hz sz) (flag hv sv)).1.symm⟩)))
      refine .inr (.inl ⟨q.positive, ?_, hk⟩)
      rintro rfl
      exact q.seen (dim v sv) l.sub dk (flag hv sv)
    | tz tv sz _ _ l =>
      exact .inr (.inl ⟨q.positive, pos hv tv, by rintro rfl; exact q.last l (flag hz sz)⟩)
    | tm tv sz tz eq l =>
      by_cases hk : k = 0
      · subst k
        have ray : Ray a b (L z) :=
          (kept.mp ((Finset.mem_union.mp ((Finset.mem_union.mp hz).resolve_right
            (fun p => tz (kept.mp p).1))).resolve_left (fun p => sz (kept.mp p).1))).2
        have q' : ticket r a b j (L v) :=
          (kept.mp ((Finset.mem_union.mp hv).resolve_left
            (fun w => Finset.disjoint_left.mp h.dis (old j w) tv))).2
        unfold Ray at ray
        rw [l] at ray
        unfold ticket at q'
        rw [eq] at q'
        refine .inr (.inr (.inr (.inr ⟨rfl, ?_⟩)))
        rcases q with ⟨rfl, p⟩ | ⟨rfl, p⟩ <;> rcases q' with ⟨rfl, t⟩ | ⟨rfl, t⟩
        · rfl
        · exact (ray.elim (fun u => u.2 t.1) (fun u => u.2 p.1)).elim
        · exact (ray.elim (fun u => u.2 p.1) (fun u => u.2 t.1)).elim
        · rfl
      exact .inr (.inl ⟨q.positive, pos hv tv, hk⟩)
  have rot : ∀ i j k : Fin 3, Ak 2 i j k → Ak 2 j k i := by unfold Ak; decide
  have ext {i j k : Fin 3} {u v z : β} (p : u ∈ keep L t (ticket r a b i))
      (hv : v ∈ box L s m t r a b χ j) (hz : z ∈ box L s m t r a b χ k)
      (e : G.H u v z) : Ak 2 i j k := by
    obtain ⟨p, q⟩ := kept.mp p
    rcases h.edge p (mem _ hv) (mem _ hz) e with ⟨rfl, rfl⟩ | l | l
    · exact .inr (.inl ⟨q.positive, pos hv p, pos hz p⟩)
    · exact code p q hv hz l
    · have swap : ∀ i j k : Fin 3, Ak 2 i k j → Ak 2 i j k := by unfold Ak; decide
      exact swap _ _ _ (code p q hz hv l)
  rcases Finset.mem_union.mp hu with p | p
  case inr => exact ext p hv hz e
  rcases Finset.mem_union.mp hv with q | q
  case inr => exact rot _ _ _ (rot _ _ _ (ext q hz hu (h.symm.rot e)))
  rcases Finset.mem_union.mp hz with u' | u'
  case inr => exact rot _ _ _ (ext u' hu hv (h.symm.rot (h.symm.rot e)))
  exact h.base.project p q u' e

end Shannon.Layer.Active.Return
