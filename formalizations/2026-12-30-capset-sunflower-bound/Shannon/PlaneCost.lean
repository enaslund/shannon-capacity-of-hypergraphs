module

public import Shannon.PlaneRows

@[expose] public section

/-!
# Pricing the three images of a plane

Full images use a ternary quotient. Each line image needs one
successful cut, and the zero images remain available for another
trial. Pairs through an attached vertex have identical upper images.
-/

noncomputable section
namespace Shannon.Layer.Active.Projection
open Tensor Target Flags Axial Projective
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E β : Type} [AddCommGroup E] [Module F E] [Finite E] {G : Model β}
  {L : β → Flag E} {s t r u : Finset β} {w : β → ℝ} {V : Global cap}
  {X Y Z : Flag E} {a b : Form E}

lemma full_price (V : Global cap) (f : System 1 G L s) (hw : ∀ i, 0 ≤ w i)
    (e : ∀ i ∈ s, both a b (L i)) :
    capacity C3/3 * (∑ i ∈ s, w i) ≤ cost V G w s := by
  choose! x hx using fun i (h : i ∈ s) => choose_basis (f.dims h)
  let c (i : β) := color (image a b (x i)).1
  have proj {i j k} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (h : Edge (L i) (L j) (L k)) :
      C3 (c i) (c j) (c k) ∧ c i ≠ c j :=
    rainbow (big (hx i hi) (e i hi)) (big (hx j hj) (e j hj)) (big (hx k hk) (e k hk))
      ((of_edge (hx i hi) (hx j hj) (hx k hk) h).map (a.prod b).toAddMonoidHom)
  let group (d : Fin 3) := s.filter fun i => c i = d
  let v (d : Fin 3) := ∑ i ∈ group d, w i
  have eq : (∑ i ∈ s, w i) = ∑ d, v d := (Finset.sum_fiberwise _ c _).symm
  rw [eq]
  refine (Layer.average V _ (fun d => Finset.sum_nonneg fun _ _ => hw _)).trans
    (quotient V _ _ ternary s group v hw (fun _ => Finset.filter_subset _ _) ?_ ?_)
  · intro d e g i j k hi hj hk h
    obtain ⟨ui,rfl⟩ := Finset.mem_filter.mp hi
    obtain ⟨uj,rfl⟩ := Finset.mem_filter.mp hj
    obtain ⟨uk,rfl⟩ := Finset.mem_filter.mp hk
    rcases f.edges ui uj uk h with ⟨rfl,rfl⟩|p|p
    · exact C3_diag _
    · exact (proj ui uj uk p).1
    change C3 _ _ _
    rw [C3,add_right_comm]
    exact (proj ui uk uj p).1
  intro d
  refine (f.sub (show group d ⊆ s from Finset.filter_subset _ _)).free V hw ?_
  intro i j k hi hj hk h
  obtain ⟨hi,x⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,y⟩ := Finset.mem_filter.mp hj
  exact (proj hi hj (Finset.mem_filter.mp hk).1 h).2 (x.trans y.symm)

def rest (a b : Form E) (X : Flag E) := first a b X ∨ second a b X ∨ neither a b X

omit [Finite E] in
lemma excluded (h : both a b X) (p : rest a b Y) (e : X.2 = Y.2) : False := by
  change hit a X.2 ∧ hit b (X.2 ⊓ a.ker : Space E) at h
  rw [e] at h
  rcases p with p|p|p
  · exact p.2 h.2
  · exact p.1 h.1
  exact p.1 h.1

lemma cross (g : Symm G) (h : Attached G L s t) (f : System 1 G L s)
    (p : r ⊆ s) (pr : ∀ i ∈ r, rest a b (L i)) :
    Apart G (r ∪ t) (r ∪ t) (keep L s (both a b)) := by
  intro i j k hi hj hk e
  obtain ⟨sk,pk⟩ := kept.mp hk
  have sub : r ∪ t ⊆ s ∪ t := Finset.union_subset_union_left p
  have mix {i j} (hi : i ∈ t) (hj : j ∈ r ∪ t) (e : G.H k i j) : False := by
    obtain ⟨sj,eq⟩ := h.pair sk hi (sub hj) e
    exact excluded pk (pr j ((Finset.mem_union.mp hj).resolve_right
      (Finset.disjoint_left.mp h.dis sj))) eq
  rcases Finset.mem_union.mp hi with x|x
  swap
  · exact mix x hj (g.rot (g.rot e))
  rcases Finset.mem_union.mp hj with y|y
  swap
  · exact mix y hi (g.swap (g.rot e))
  obtain ⟨u,hu⟩ := choose_basis (f.dims sk)
  obtain ⟨v,hv⟩ := choose_basis (f.dims (p x))
  obtain ⟨z,hz⟩ := choose_basis (f.dims (p y))
  rcases f.edges sk (p x) (p y) (g.rot (g.rot e)) with ⟨rfl,_⟩|e|e
  · exact excluded pk (pr _ x) rfl
  · exact blocked (big hu pk) (small hv (pr _ x)) (small hz (pr _ y))
      ((of_edge hu hv hz e).map (a.prod b).toAddMonoidHom)
  exact blocked (big hu pk) (small hz (pr _ y)) (small hv (pr _ x))
    ((of_edge hu hz hv e).map (a.prod b).toAddMonoidHom)


omit [Finite E] in
private lemma shrink (h : Attached G L s t) (p : r ⊆ t) : Attached G L s r :=
  ⟨h.dis.mono_right p,fun _ _ _ x y z e => h.pair x (p y)
    (Finset.union_subset_union Finset.Subset.rfl p z) e⟩

lemma partial_line (g : Symm G) (h : Attached G L s t) (f : System 1 G L s)
    (hw : ∀ i, 0 ≤ w i) (V : Global cap) (hr : r ⊆ keep L s (front a)) :
    cost V G w t + slope V * (∑ i ∈ r, w i) ≤ cost V G w (r ∪ t) := by
  have sub : r ⊆ s := hr.trans (subset _ _ _)
  have e := f.after_cut (d := 0) a sub (fun _ hi => (kept.mp (hr hi)).2)
  have p := ((h.sub sub).cut a).charge V g hw e
  norm_num [den] at p
  linarith only [p]

def Charge (G : Model β) (L : β → Flag E) (w : β → ℝ) (V : Global cap) (q : ℝ) : Prop :=
  ∀ ⦃s t : Finset β⦄, System 1 G L s → Attached G L s t →
    cost V G w t + q * (∑ i ∈ s, w i) ≤ cost V G w (s ∪ t)

def mass (w : β → ℝ) (L : β → Flag E) (s : Finset β) (p : Flag E → Prop) :=
  ∑ i ∈ keep L s p, w i

lemma trial (g : Symm G) (h : Attached G L s t) (f : System 1 G L s)
    (hw : ∀ i, 0 ≤ w i) {q : ℝ} (pay : Charge G L w V q) (a b : Form E) :
    cost V G w t + slope V*mass w L s (first a b) + slope V*mass w L s (second a b) +
      q*mass w L s (neither a b) + slope V * (capacity C3/3) * mass w L s (both a b) ≤
    cost V G w (s ∪ t) := by
  let X := keep L s (both a b)
  let Y := keep L s (first a b)
  let Z := keep L s (second a b)
  let U := keep L s (neither a b)
  let A := keep L s (missed a)
  have ax : Y ⊆ keep L s (front a) := fun _ hi => kept.mpr ⟨(kept.mp hi).1,(kept.mp hi).2.1⟩
  have az : Z ⊆ keep L A (front b) := fun _ hi =>
    kept.mpr ⟨kept.mpr ⟨(kept.mp hi).1,(kept.mp hi).2.1⟩,(kept.mp hi).2.2⟩
  have au : U ⊆ keep L A (missed b) := fun _ hi =>
    kept.mpr ⟨kept.mpr ⟨(kept.mp hi).1,(kept.mp hi).2.1⟩,(kept.mp hi).2.2⟩
  have h₁ : Attached G L A (Y ∪ t) := shrink (h.tail f g a) (Finset.union_subset_union_left ax)
  have h₂ : Attached G L U (Z ∪ (Y ∪ t)) := shrink
    ((h₁.tail (f.sub (subset _ _ _)) g b).sub au) (Finset.union_subset_union_left az)
  have b₁ := partial_line g h f hw V ax
  have b₂ := partial_line g h₁ (f.sub (subset _ _ _)) hw V az
  have b₃ := pay (f.sub (subset _ _ _)) h₂
  let D := U ∪ (Z ∪ Y)
  have dr : D ⊆ s := Finset.union_subset (subset _ _ _) (Finset.union_subset (subset _ _ _) (subset _ _ _))
  have e (i) (hi : i ∈ D) : rest a b (L i) := by
    rcases Finset.mem_union.mp hi with x|x
    · exact Or.inr (Or.inr (kept.mp x).2)
    rcases Finset.mem_union.mp x with x|x
    · exact Or.inr (Or.inl (kept.mp x).2)
    exact Or.inl (kept.mp x).2
  have p := ordered_cost V hw (show X ⊆ s ∪ t from (subset _ _ _).trans Finset.subset_union_left)
    (Finset.union_subset_union_left dr) g (cross g h f dr e)
  have e₁ := (endpointLaws V).sun_estimate _ _ (cost_nonneg V G w X) (cost_nonneg V G w (D ∪ t))
  have e₂ := mul_le_mul_of_nonneg_left (full_price V (f.sub (show X ⊆ s from subset _ _ _))
    hw (a := a) (b := b) (fun _ hi => (kept.mp hi).2)) (slope_nonneg V)
  rw [show D ∪ t = U ∪ (Z ∪ (Y ∪ t)) by simp [D,Finset.union_assoc]] at e₁ p
  change cost V G w t + slope V*(∑ i ∈ Y, w i) + slope V*(∑ i ∈ Z, w i) +
    q*(∑ i ∈ U, w i) + slope V * (capacity C3/3) * (∑ i ∈ X, w i) ≤ _
  linarith only [b₁,b₂,b₃,e₁.trans p,e₂]

end Shannon.Layer.Active.Projection
