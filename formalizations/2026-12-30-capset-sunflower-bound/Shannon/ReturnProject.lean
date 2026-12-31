module

public import Shannon.ReturnSplit

@[expose] public section

/-!
# The signed quotient including the new letters
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


variable {a b r : Form E} {x : β → Prop} {f : β → E} {χ : Space E → Prop}
  {i j k : Fin 3} {X Y : Flag E} {K : Space E}

def ticket (r a b : Form E) (i : Fin 3) (X : Flag E) : Prop :=
  (i=1 ∧ Ride r a b X.1) ∨ (i=2 ∧ Ride r b a X.1)

def box (L : β → Flag E) (s m t : Finset β) (r a b : Form E) (χ : Space E → Prop)
    (i : Fin 3) := placed L s m a b χ i ∪ keep L t (ticket r a b i)

omit [Finite E] in
lemma ticket.positive (g : ticket r a b i X) : i ≠ 0 := by
  rcases g with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

lemma ticket.seen (g : ticket r a b i X) (u : Dims d Y) (l : Y.1 ≤ X.1)
    (dk : Module.finrank F X.1 = d+1) : ¬Core a b Y := by
  rcases g with ⟨_,p⟩|⟨_,p⟩
  · exact p.seen u l dk
  · exact fun h => p.seen u l dk h.swap

omit [Finite E] in
lemma ticket.last (g : ticket r a b i X) (e : Y.1 = X.1 ⊓ r.ker) : ¬Core a b Y := by
  rcases g with ⟨_,p⟩|⟨_,p⟩
  · exact fun h => h.1 (e.symm ▸ p.1)
  · exact fun h => h.2.1 (e.symm ▸ p.1)

lemma Side.force (p : Side r K X Y) (dx : Dims d X) (dk : Module.finrank F K = d+1)
    (t : ticket r a b i (K,K)) (g : Core a b Y) (v : Read a b χ j X) :
    j = i ∧ χ Y.1 := by
  have h (a b : Form E) (q : Ride r a b K) (g : Core a b Y) (hx : hit (a+b) X.2) :
      ¬ Core a b X ∧ ¬ Arm b a χ X ∧ (Arm a b χ X → χ Y.1) := by
    obtain ⟨ha,hb,e⟩ := p.core dx dk q hx g
    refine ⟨fun u => u.2.1 hb,fun u => u.elim (fun w => ha (w.2.mono inf_le_left))
      (fun w => w.1 (hb.mono dx.1)),fun u => ?_⟩
    rw [e]
    exact (u.resolve_left fun w => ha (w.1.mono dx.1)).2.2
  have hit' := v.active dx.1
  rcases t with ⟨rfl,q⟩|⟨rfl,q⟩
  · obtain ⟨n,s,f⟩ := h a b q g hit'
    fin_cases j
    · exact (n v).elim
    · exact ⟨rfl,f v⟩
    · exact (s v).elim
  · obtain ⟨n,s,f⟩ := h b a q g.swap (by rwa [add_comm])
    fin_cases j
    · exact (n (Core.swap v)).elim
    · exact (s v).elim
    · exact ⟨rfl,f v⟩

lemma Pack.project (h : Pack d G L s m t x f r) {u v z : β}
    (hu : u ∈ box L s m t r a b χ i) (hv : v ∈ box L s m t r a b χ j)
    (hz : z ∈ box L s m t r a b χ k) (e : G.H u v z) : Ak 2 i j k := by
  have old (l : Fin 3) : placed L s m a b χ l ⊆ s ∪ m :=
    Finset.union_subset_union (subset _ _ _) (subset _ _ _)
  have mem (l : Fin 3) : box L s m t r a b χ l ⊆ s ∪ m ∪ t :=
    Finset.union_subset_union (old l) (subset _ _ _)
  have flag {l : Fin 3} {y : β} (u : y ∈ box L s m t r a b χ l) (y' : y ∈ s) :
      Read a b χ l (L y) := by
    rcases Finset.mem_union.mp u with p|p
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
      exact .inr (.inl ⟨q.positive,by rintro rfl; exact q.seen (dim v sv) (lo.le.trans inc) dk (flag hv sv),
        by rintro rfl; exact q.seen (dim z sz) inc dk (flag hz sz)⟩)
    | xz sv sz _ _ l =>
      by_cases hk : k = 0
      · subst k
        exact .inr (.inr (.inr (.inr ⟨rfl,(l.force (dim v sv) dk q (flag hz sz) (flag hv sv)).1.symm⟩)))
      exact .inr (.inl ⟨q.positive,by rintro rfl; exact q.seen (dim v sv) l.sub dk (flag hv sv),hk⟩)
    | tz tv sz _ _ l =>
      exact .inr (.inl ⟨q.positive,pos hv tv,by rintro rfl; exact q.last l (flag hz sz)⟩)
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
        refine .inr (.inr (.inr (.inr ⟨rfl,?_⟩)))
        rcases q with ⟨rfl,p⟩|⟨rfl,p⟩ <;> rcases q' with ⟨rfl,t⟩|⟨rfl,t⟩
        · rfl
        · exact (ray.elim (fun u => u.2 t.1) (fun u => u.2 p.1)).elim
        · exact (ray.elim (fun u => u.2 p.1) (fun u => u.2 t.1)).elim
        · rfl
      exact .inr (.inl ⟨q.positive,pos hv tv,hk⟩)
  have rot : ∀ i j k : Fin 3, Ak 2 i j k → Ak 2 j k i := by unfold Ak; decide
  have ext {i j k : Fin 3} {u v z : β} (p : u ∈ keep L t (ticket r a b i))
      (hv : v ∈ box L s m t r a b χ j) (hz : z ∈ box L s m t r a b χ k)
      (e : G.H u v z) : Ak 2 i j k := by
    obtain ⟨p,q⟩ := kept.mp p
    rcases h.edge p (mem _ hv) (mem _ hz) e with ⟨rfl,rfl⟩|l|l
    · exact .inr (.inl ⟨q.positive,pos hv p,pos hz p⟩)
    · exact code p q hv hz l
    · have swap : ∀ i j k : Fin 3, Ak 2 i k j → Ak 2 i j k := by unfold Ak; decide
      exact swap _ _ _ (code p q hz hv l)
  rcases Finset.mem_union.mp hu with p|p
  case inr => exact ext p hv hz e
  rcases Finset.mem_union.mp hv with q|q
  case inr => exact rot _ _ _ (rot _ _ _ (ext q hz hu (h.symm.rot e)))
  rcases Finset.mem_union.mp hz with u'|u'
  case inr => exact rot _ _ _ (ext u' hu hv (h.symm.rot (h.symm.rot e)))
  exact h.base.project p q u' e

end Shannon.Layer.Active.Return
