module

public import Shannon.FlagCut
public import Shannon.OrderedTransfer
public import Shannon.SignedLine

@[expose] public section

/-!
# Ordered layers indexed by the upper space

Suppose the only mixed triples use two flags with equal upper spaces.
On rank zero a row partitions the points into an independent doubled
part and a smaller problem. Cutting larger ranks first gives a uniform
coefficient for adjoining such flags to an arbitrary set.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E β : Type} [AddCommGroup E] [Module F E] [Finite E] {G : Model β}
  {L : β → Flag E} {s t u v : Finset β} {w : β → ℝ} {d : ℕ} {V : Global cap}

structure Attached (G : Model β) (L : β → Flag E) (s t : Finset β) : Prop where
  dis : Disjoint s t
  pair : ∀ ⦃i j k⦄, i ∈ s → j ∈ t → k ∈ s ∪ t → G.H i j k →
    k ∈ s ∧ (L i).2 = (L k).2

omit [Finite E] in
lemma Attached.sub (h : Attached G L s t) (hu : u ⊆ s) : Attached G L u t := by
  refine ⟨h.dis.mono_left hu,?_⟩
  intro i j k hi hj hk e
  obtain ⟨hs,f⟩ := h.pair (hu hi) hj (Finset.union_subset_union_left hu hk) e
  exact ⟨(Finset.mem_union.mp hk).resolve_right (Finset.disjoint_left.mp h.dis hs),f⟩

omit [Finite E] in
lemma Attached.cut (h : Attached G L s t) (a : Form E) :
    Attached G (fun i => Active.cut a (L i)) s t := by
  exact ⟨h.dis,fun _ _ _ hi hj hk e => (h.pair hi hj hk e).imp_right
    (fun p => congrArg (· ⊓ a.ker) p)⟩

lemma Attached.tail (h : Attached G L s t) (f : System d G L s) (g : Symm G)
    (a : Form E) :
    Attached G L (keep L s (missed a)) (keep L s (front a) ∪ t) := by
  let X := keep L s (front a)
  let Y := keep L s (missed a)
  have same {i j} (p : i ∈ Y) (q : j ∈ X) (e : (L i).2 = (L j).2) : False := by
    have m : hit a (L j).1 := (kept.mp q).2
    exact (kept.mp p).2 (m.mono ((f.dims (kept.mp q).1).1.trans e.ge))
  have dis : Disjoint Y (X ∪ t) := Finset.disjoint_union_right.mpr
    ⟨Finset.disjoint_left.mpr (fun i hi hj => same hi hj rfl),h.dis.mono_left (subset _ _ _)⟩
  refine ⟨dis,?_⟩
  intro i j k hi hj hk e
  have sub : Y ∪ (X ∪ t) ⊆ s ∪ t :=
    Finset.union_subset (Finset.Subset.trans (subset _ _ _) Finset.subset_union_left)
      (Finset.union_subset_union_left (subset _ _ _))
  rcases Finset.mem_union.mp hj with x|y
  · exfalso
    rcases Finset.mem_union.mp hk with z|z
    · rcases f.separate e (.inr hi) (.inl x) (.inr z) with b|b
      · exact same hi b.1 rfl
      · exact same b.2.1 x rfl
    · rcases Finset.mem_union.mp z with r|r
      · rcases f.separate e (.inr hi) (.inl x) (.inl r) with b|b
        · exact same hi b.1 rfl
        · exact same b.2.1 x rfl
      · exact same hi x (h.pair (kept.mp hi).1 r (Finset.mem_union_left _ (kept.mp x).1)
          (g.swap (g.rot (g.rot e)))).2
  · obtain ⟨z,p⟩ := h.pair (kept.mp hi).1 y (sub hk) e
    exact ⟨kept.mpr ⟨z,by unfold missed; rw [← p]; exact (kept.mp hi).2⟩,p⟩

abbrev slope (V : Global cap) := Six.EndpointLaws.slope (S V)

lemma slope_nonneg (V : Global cap) : 0 ≤ slope V :=
  (by norm_num : (0:ℝ) ≤ 1/2).trans (endpointLaws V).slope_lower

lemma points_cut (f : System 0 G L s) {i j k : β}
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (e : G.H i j k) {a : Form E}
    (p : hit a (L i).2) (q : ¬hit a (L j).2) : hit a (L k).2 := by
  have aux {X Y Z : Flag E} (p : hit a X.2) (q : ¬hit a Y.2)
      (x : Dims 0 X) (y : Dims 0 Y) (e : Edge X Y Z) : hit a Z.2 := by
    obtain ⟨i,j,k,r,b,c,d⟩ := common_zero x y e
    rw [b,hit_adjoin (fun g => g bot_le)] at p
    rw [c] at q
    rw [d,hit_adjoin (fun g => g bot_le)]
    have h := congrArg a r
    rw [map_add,map_add,p,show a j = 0 from miss q (here _ _),add_zero,map_zero] at h
    exact add_left_cancel (h.trans (double _).symm)
  rcases f.edges hi hj hk e with ⟨rfl,rfl⟩|h|h
  · exact p
  · exact aux p q (f.dims hi) (f.dims hj) h
  · obtain ⟨x,y,z,r,b,d,c⟩ := common_zero (f.dims hi) (f.dims hk) h
    exact aux p q (f.dims hi) (f.dims hj)
      (.inl ⟨⊥,x,z,y,by rwa [add_right_comm],Prod.ext (f.dims hi).bottom b,
        Prod.ext (f.dims hj).bottom c,Prod.ext (f.dims hk).bottom d⟩)

lemma System.active_free (V : Global cap) (f : System 0 G L s) (hw : ∀ i, 0 ≤ w i)
    (a : Form E) : ∑ i ∈ keep L s (active a), w i ≤ cost V G w (keep L s (active a)) := by
  have dx := subset L s (active a)
  exact (f.sub dx).free V hw (by
    intro i j k hi hj hk e
    obtain ⟨x,y,z,r,b,c,d⟩ := common_zero (f.dims (dx hi)) (f.dims (dx hj)) e
    have b' : hit a (L i).2 := (kept.mp hi).2
    have c' : hit a (L j).2 := (kept.mp hj).2
    have d' : hit a (L k).2 := (kept.mp hk).2
    rw [b] at b'
    rw [c] at c'
    rw [d] at d'
    exact no_common r (fun h => h bot_le) b' c' d')

private lemma base (V : Global cap) (g : Symm G) (hw : ∀ i, 0 ≤ w i)
    (f : System 0 G L s) (h : Attached G L s t) :
    cost V G w t + slope V * (∑ i ∈ s, w i) ≤ cost V G w (s ∪ t) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp
  obtain ⟨a,_,ha⟩ := Finset.exists_lt_of_lt_expect (f := fun a : Form E =>
    ind (hit a (L i).2)) Finset.univ_nonempty
    (show (0:ℝ) < _ by rw [prob_hit (f.dims hi).2.2]; norm_num)
  have ai : hit a (L i).2 := by by_contra q; simp [ind,q] at ha
  let X := keep L s (active a)
  let Y := keep L s (missed a)
  have dx : X ⊆ s := subset _ _ _
  have dy : Y ⊂ s := ⟨subset _ _ _,fun e => (kept.mp (e hi)).2 ai⟩
  have cross : Apart G (Y ∪ t) (Y ∪ t) X := by
    intro j k l hj hk hl e
    have no {j k} (hj : j ∈ t) (hk : k ∈ Y ∪ t) (r : G.H l j k) : False := by
      obtain ⟨p,q⟩ := h.pair (dx hl) hj (Finset.union_subset_union_left dy.1 hk) r
      have y := (Finset.mem_union.mp hk).resolve_right (Finset.disjoint_left.mp h.dis p)
      apply (kept.mp y).2
      rw [← q]
      exact (kept.mp hl).2
    rcases Finset.mem_union.mp hj with x|x
    · rcases Finset.mem_union.mp hk with y|y
      · exact (kept.mp y).2 (points_cut f (dx hl) (dy.1 x) (dy.1 y) (g.rot (g.rot e))
          (kept.mp hl).2 (kept.mp x).2)
      · exact no y hj (g.swap (g.rot e))
    · exact no x hk (g.rot (g.rot e))
  have pay := ordered_cost V hw (dx.trans Finset.subset_union_left)
    (Finset.union_subset_union_left dy.1) g cross
  have step := (endpointLaws V).sun_estimate _ _ (cost_nonneg V G w X) (cost_nonneg V G w (Y ∪ t))
  have free := f.active_free V hw a
  have rec' := ih _ dy (f.sub dy.1) (h.sub dy.1)
  have eq : (∑ i ∈ s, w i) = (∑ i ∈ X, w i) + ∑ i ∈ Y, w i :=
    by simpa only [X,Y,keep,active,missed] using
      (Finset.sum_filter_add_sum_filter_not s (fun i => hit a (L i).2) w).symm
  rw [eq,mul_add,add_comm (_ * ∑ i ∈ X, w i),← add_assoc]
  exact (add_le_add rec' (mul_le_mul_of_nonneg_left free (slope_nonneg V))).trans (step.trans pay)

theorem Attached.bound (V : Global cap) (g : Symm G) (hw : ∀ i, 0 ≤ w i)
    (f : System d G L s) (h : Attached G L s t) {q : ℝ} (hq : q < slope V / 2) :
    cost V G w t + q / den d * (∑ i ∈ s, w i) ≤ cost V G w (s ∪ t) := by
  induction d generalizing s t L q with
  | zero =>
    apply le_trans _ (base V g hw f h)
    apply add_le_add le_rfl
    refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => hw _)
    norm_num [den]; linarith
  | succ d step =>
    induction s using Finset.strongInductionOn generalizing t with
    | _ s ih =>
    by_cases hp : 0 < ∑ i ∈ s, w i
    swap
    · rw [le_antisymm (not_lt.mp hp) (Finset.sum_nonneg fun _ _ => hw _),mul_zero,add_zero]
      exact cost_mono _ _ _ Finset.subset_union_right
    obtain ⟨y,hy,hy'⟩ := exists_between hq
    obtain ⟨a,sub,ha⟩ := f.row hp hy
    have dx := subset L s (front a)
    have x := step (f.after_cut a dx (fun _ hi => (kept.mp hi).2)) ((h.sub dx).cut a) hy'
    have z := ih _ sub (f.sub sub.1) (h.tail f g a)
    refine (add_le_add le_rfl ha).trans ?_
    rw [← add_assoc]
    exact (add_le_add x le_rfl).trans (z.trans
      (cost_mono _ _ _ (Finset.union_subset (sub.1.trans Finset.subset_union_left)
        (Finset.union_subset_union_left dx))))

theorem Attached.charge (V : Global cap) (g : Symm G) (hw : ∀ i, 0 ≤ w i)
    (f : System d G L s) (h : Attached G L s t) :
    cost V G w t + (slope V / 2) / den d * (∑ i ∈ s, w i) ≤ cost V G w (s ∪ t) := by
  by_cases hp : 0 < ∑ i ∈ s, w i
  swap
  · rw [le_antisymm (not_lt.mp hp) (Finset.sum_nonneg fun _ _ => hw _),mul_zero,add_zero]
    exact cost_mono _ _ _ Finset.subset_union_right
  rw [← le_sub_iff_add_le',← le_div_iff₀ hp,div_le_iff₀ (den_pos d)]
  by_contra! e
  obtain ⟨x,hx,hx'⟩ := exists_between e
  have v := h.bound V g hw f hx'
  rw [← le_sub_iff_add_le',← le_div_iff₀ hp,div_le_iff₀ (den_pos d)] at v
  exact (not_lt.mpr v) hx

end Shannon.Layer.Active
