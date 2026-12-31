module

public import Shannon.ReturnGates

@[expose] public section

/-!
# Incidences preserved by a high cut
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


variable {a b r : Form E} {x : β → Prop} {f : β → E}

/-- An ordinary flag has type X or Z. An X has an affine lift.
The lower space of a returning letter stores its whole kernel. -/
inductive Link (L : β → Flag E) (s t : Finset β) (x : β → Prop) (f : β → E)
    (r : Form E) (i j k : β) : Prop
  | xx (sj : j ∈ s) (sk : k ∈ s) (xj : x j) (xk : x k)
    (lower : (L j).1 = (L k).1) (upper : (L k).2 = (L i).1)
    (lift : f j + f k ∈ (L j).2) (diff : f j + f k ∉ (L j).1)
  | xz (sj : j ∈ s) (sk : k ∈ s) (xj : x j) (zk : ¬x k)
    (side : Side r (L i).1 (L j) (L k))
  | tz (tj : j ∈ t) (sk : k ∈ s) (zk : ¬x k)
    (same : (L j).1 = (L i).1) (floor : (L k).1 = (L i).1 ⊓ r.ker)

  | tm (tj : j ∈ t) (sk : k ∉ s) (tk : k ∉ t)
    (same : (L j).1 = (L i).1) (floor : (L k).1 = (L i).1 ⊓ r.ker)

structure Pack (d : ℕ) (G : Model β) (L : β → Flag E) (s m t : Finset β)
    (x : β → Prop) (f : β → E) (r : Form E) : Prop where
  base : Marked d G L s m
  symm : Symm G
  kinds : ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s → G.H i j k → x i → x j
  dis : Disjoint (s ∪ m) t
  dim : ∀ ⦃i⦄, i ∈ t → Module.finrank F (L i).1 = d+1
  live : ∀ ⦃i⦄, i ∈ t → hit r (L i).1
  edge : ∀ ⦃i j k⦄, i ∈ t → j ∈ s ∪ m ∪ t → k ∈ s ∪ m ∪ t → G.H i j k →
    (i=j ∧ j=k) ∨ Link L s t x f r i j k ∨ Link L s t x f r i k j

def Charts (n : ℕ) (G : Model β) (L : β → Flag E) (s : Finset β) (x : β → Prop) :=
  Scope (some n) G L (s.filter x) ∧ Scope (some n) G L (s.filter fun i => ¬x i)

lemma Charts.cut (c : Charts n G L s x) (h : System (d+1) G L s) (a : Form E) :
    Charts n G (fun i => Active.cut a (L i)) (keep L s (front a)) x := by
  constructor
  · exact c.1.front (h.sub (Finset.filter_subset _ _)) a
      (fun i hi => Finset.mem_filter.mpr ⟨(kept.mp (Finset.mem_filter.mp hi).1).1,(Finset.mem_filter.mp hi).2⟩)
      (fun _ hi => (kept.mp (Finset.mem_filter.mp hi).1).2)
  · exact c.2.front (h.sub (Finset.filter_subset _ _)) a
      (fun i hi => Finset.mem_filter.mpr ⟨(kept.mp (Finset.mem_filter.mp hi).1).1,(Finset.mem_filter.mp hi).2⟩)
      (fun _ hi => (kept.mp (Finset.mem_filter.mp hi).1).2)

def advance (r a : Form E) (X : Flag E) := hit a (X.1 ⊓ r.ker)

omit [Finite E] in
lemma shift (a : Form E) (L : β → Flag E) (f : β → E) :
    ∃ g : β → E, ∀ i, hit a (L i).1 → g i + f i ∈ (L i).1 ∧ a (g i) = 0 := by
  have h (i : β) : ∃ y : E, hit a (L i).1 → y + f i ∈ (L i).1 ∧ a y = 0 := by
    by_cases e : hit a (L i).1
    · obtain ⟨v,hv,p⟩ := hit_iff.mp e
      refine ⟨a (f i) • v + f i,fun _ => ⟨?_,?_⟩⟩
      · rw [add_assoc,double,add_zero]; exact Submodule.smul_mem _ _ hv
      · simp [p,double]
    · exact ⟨0,fun p => (e p).elim⟩
  exact Classical.axiomOfChoice h

omit [Finite E] in
lemma Link.cut {i j k : β} (h : Link L s t x f r i j k) (p : ∀ i ∈ s, (L i).1 ≤ (L i).2)
    (hj : hit a (L j).1) (hk : hit a (L k).1)
    (hj' : j ∈ t → advance r a (L j)) {g : β → E}
    (q : ∀ i, hit a (L i).1 → g i + f i ∈ (L i).1 ∧ a (g i) = 0) :
    Link (fun i => Active.cut a (L i)) (keep L s (front a)) (keep L t (advance r a)) x g r i j k := by
  cases h with
  | xx sj sk xj xk lo up l y =>
    have h' := (q k hk).1
    rw [← lo] at h'
    have z : (g j + g k) + (f j + f k) ∈ (L j).1 := by
      rw [add_add_add_comm]; exact Submodule.add_mem _ (q j hj).1 h'
    refine .xx (kept.mpr ⟨sj,hj⟩) (kept.mpr ⟨sk,hk⟩) xj xk (congrArg (· ⊓ a.ker) lo)
      (congrArg (· ⊓ a.ker) up) (Submodule.mem_inf.mpr ⟨?_,?_⟩) ?_
    · simpa only [add_assoc (g j + g k), double,add_zero] using Submodule.add_mem _ (p j sj z) l
    · simp [LinearMap.mem_ker,(q j hj).2,(q k hk).2]
    · intro bad
      apply y
      simpa only [← add_assoc,double,zero_add] using
        Submodule.add_mem _ (show g j + g k ∈ (L j).1 from bad.1) z
  | xz sj sk xj zk u =>
    exact .xz (kept.mpr ⟨sj,hj⟩) (kept.mpr ⟨sk,hk⟩) xj zk (u.cut (p j sj) hj hk)
  | tz tj sk zk u l =>
    exact .tz (kept.mpr ⟨tj,hj' tj⟩) (kept.mpr ⟨sk,hk⟩) zk (congrArg (· ⊓ a.ker) u)
      (by simp only [Active.cut,l,inf_right_comm])

  | tm tj sk tk u l =>
    exact .tm (kept.mpr ⟨tj,hj' tj⟩) (fun y => sk (kept.mp y).1)
      (fun y => tk (kept.mp y).1) (congrArg (· ⊓ a.ker) u)
      (by simp only [Active.cut,l,inf_right_comm])

lemma Pack.cut (h : Pack (d+1) G L s m t x f r) (a : Form E) :
    ∃ g : β → E, Pack d G (fun i => Active.cut a (L i)) (keep L s (front a))
      (keep L m (front a)) (keep L t (advance r a)) x g r := by
  obtain ⟨g,hg⟩ := shift a L f
  have sub := Finset.union_subset_union (subset L s (front a)) (subset L m (front a))
  refine ⟨g,h.base.cut a,h.symm,fun _ _ _ hi hj hk =>
    h.kinds (kept.mp hi).1 (kept.mp hj).1 (kept.mp hk).1,
    h.dis.mono sub (subset _ _ _),?_,?_,?_⟩
  · intro i hi
    obtain ⟨hi,q⟩ := kept.mp hi
    exact rank_cut ((show hit a ((L i).1 ⊓ r.ker) from q).mono inf_le_left) (h.dim hi)
  · exact fun _ hi => exchange (h.live (kept.mp hi).1) (kept.mp hi).2
  have mem {i : β} (hi : i ∈ keep L s (front a) ∪ keep L m (front a) ∪ keep L t (advance r a)) :
      i ∈ s ∪ m ∪ t ∧ hit a (L i).1 ∧ (i ∈ t → advance r a (L i)) := by
    refine ⟨Finset.union_subset_union sub (subset _ _ _) hi,?_⟩
    rcases Finset.mem_union.mp hi with p|p
    · exact ⟨(Finset.mem_union.mp p).elim (fun y => (kept.mp y).2) (fun y => (kept.mp y).2),
        fun y => (Finset.disjoint_left.mp h.dis (sub p) y).elim⟩
    · exact ⟨(show hit a ((L i).1 ⊓ r.ker) from (kept.mp p).2).mono inf_le_left,
        fun _ => (kept.mp p).2⟩
  intro i j k hi hj hk e
  obtain ⟨hj,aj,bj⟩ := mem hj
  obtain ⟨hk,ak,bk⟩ := mem hk
  have z (i) (hi : i ∈ s) := (h.base.flags.dims hi).1
  exact (h.edge (kept.mp hi).1 hj hk e).imp_right fun p =>
    p.imp (fun y => y.cut z aj ak bj hg) (fun y => y.cut z ak aj bk hg)

end Shannon.Layer.Active.Return
