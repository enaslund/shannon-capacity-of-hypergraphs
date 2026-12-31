module

public import Shannon.ProjectiveAverage
public import Shannon.ActiveLayer
public import Shannon.FlagCut

@[expose] public section

/-!
# Independent selections at rank one

Project the lower generator and an extension onto four binary coordinates.
The test is the four-coordinate line selection of the finite flag construction.
It accepts 100 of the 256 possible pairs, including collapsed lowers.
-/

noncomputable section
namespace Shannon.Layer.Active.Selection
open Tensor Flags Projective
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

private abbrev Four := F × F × F × F

private def takes (x y : Four) : Bool :=
  let (a,b,c,d) := x
  let (u,v,w,t) := y
  if a = 1 then v != b*u
  else if b = 1 then (u == 0) && (w != c*v)
  else if c = 1 then (u == 0) && (v == 0) && (t != d*w)
  else u == 1

private def table := Finset.univ.filter fun x : Label Four => takes x.1 x.2

private lemma size : table.card = 100 := by decide +kernel

private lemma shift : ∀ x y : Four, takes x y → takes x (x+y) := by decide +kernel
private lemma triangle : ∀ x y z : Four, takes x y → takes y z → takes z x → False := by
  decide +kernel
private lemma star : ∀ x y z : Four, takes x y → takes x z → takes x (y+z) → False := by
  decide +kernel

private lemma next {x : Label Four} {a : Four} (h : takes x.1 x.2)
    (e : follows x a) : takes x.1 a := by
  rcases e with rfl|rfl
  · exact h
  · exact shift _ _ h

private lemma avoids {x y z : Label Four} (a : takes x.1 x.2) (b : takes y.1 y.2)
    (c : takes z.1 z.2) (e : link x y z) : False := by
  rcases e with ⟨p,q,e⟩|e|e
  · rw [← p] at b
    rw [← q] at c
    apply star _ _ _ a b
    rcases e with e|e
    · rwa [show x.2+y.2 = z.2 by rw [← add_zero (x.2+y.2),← double z.2,← add_assoc,e,zero_add]]
    · rw [show x.2+y.2 = x.1+z.2 by rw [← e,add_assoc,double,add_zero]]
      exact shift _ _ c
  · exact triangle _ _ _ (next a e.1) (next b e.2.1) (next c e.2.2)
  · exact triangle _ _ _ (next a e.1) (next c e.2.1) (next b e.2.2)

open scoped Classical

variable {ι β : Type} [Fintype ι] {G : Model β} {s : Finset β}
  {L : β → Flag (ι → F)} {w : β → ℝ}

private lemma density {u : Label (ι → F)} (h : distinct u) :
    𝔼 f : (ι → F) →ₗ[F] Four, ind (takes (f u.1) (f u.2)) = 25/64 := by
  have eq (f : (ι → F) →ₗ[F] Four) :
      ind (takes (f u.1) (f u.2)) = ∑ v ∈ table, ind (Prod.map f f u = v) := by
    unfold table
    rw [Finset.sum_filter, Finset.sum_eq_single (Prod.map f f u)]
    · simp [ind,Prod.map]
    · intro v _ hv
      simp [ind,Ne.symm hv]
    · simp
  simp_rw [eq]
  rw [Finset.expect_sum_comm]
  simp_rw [chance h]
  rw [Finset.sum_const,size,show Fintype.card Four = 16 by decide +kernel]
  norm_num

def Free (G : Model β) (s : Finset β) :=
  ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s → G.H i j k → i = j ∧ j = k

def available (G : Model β) (w : β → ℝ) (s : Finset β) (r : ℝ) :=
  ∃ t ⊆ s, Free G t ∧ r * (∑ i ∈ s, w i) ≤ ∑ i ∈ t, w i

theorem first (h : System 1 G L s) (w : β → ℝ) : available G w s (25/64) := by
  choose u hu using fun i : s => choose_basis (h.dims i.property)
  let A := (ι → F) →ₗ[F] Four
  let p (f : A) (i : s) := takes (f (u i).1) (f (u i).2)
  let v (f : A) := ∑ i : s, ind (p f i) * w i
  have av : 𝔼 f, v f = 25/64 * ∑ i ∈ s, w i := by
    unfold v p
    rw [Finset.expect_sum_comm,← Finset.sum_coe_sort s w,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.expect_mul,density (hu i).distinct]
  obtain ⟨f,_,hf⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  let t := Finset.univ.filter (fun i : s => p f i)
  refine ⟨t.image Subtype.val,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact j.property
  · intro i j k hi hj hk e
    obtain ⟨i,pi,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,pj,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨k,pk,rfl⟩ := Finset.mem_image.mp hk
    have ok {i : s} (h : i ∈ t) : takes (f (u i).1) (f (u i).2) := (Finset.mem_filter.mp h).2
    rcases h.edges i.property j.property k.property e with g|g|g
    · exact g
    · exact (avoids (x := Prod.map f f (u i)) (y := Prod.map f f (u j))
        (z := Prod.map f f (u k)) (ok pi) (ok pj) (ok pk)
        ((of_edge (hu i) (hu j) (hu k) g).map f.toAddMonoidHom)).elim
    · exact (avoids (x := Prod.map f f (u i)) (y := Prod.map f f (u k))
        (z := Prod.map f f (u j)) (ok pi) (ok pk) (ok pj)
        ((of_edge (hu i) (hu k) (hu j) g).map f.toAddMonoidHom)).elim
  · rw [← av,Finset.sum_image (fun _ _ _ _ p => Subtype.ext p)]
    refine (Finset.expect_le Finset.univ_nonempty hf).trans ?_
    simp [v,t,Finset.sum_filter,ind,ite_mul]


lemma combine {t u : Finset β} {a b c : ℝ}
    (ht : t ⊆ s) (hu : u ⊆ s) (dis : Disjoint t u)
    (sep : ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s → G.H i j k →
      (i ∈ t ∨ i ∈ u) → (j ∈ t ∨ j ∈ u) → (k ∈ t ∨ k ∈ u) →
      (i ∈ t ∧ j ∈ t ∧ k ∈ t) ∨ (i ∈ u ∧ j ∈ u ∧ k ∈ u))
    (bt : available G w t a) (bu : available G w u b)
    (eq : c * ∑ i ∈ s, w i ≤ a * ∑ i ∈ t, w i + b * ∑ i ∈ u, w i) :
    available G w s c := by
  obtain ⟨x,hx,px,wx⟩ := bt
  obtain ⟨y,hy,py,wy⟩ := bu
  refine ⟨x ∪ y,Finset.union_subset (hx.trans ht) (hy.trans hu),?_,?_⟩
  · intro i j k hi hj hk e
    have hs := Finset.union_subset (hx.trans ht) (hy.trans hu)
    have lift {a} (h : a ∈ x ∪ y) := (Finset.mem_union.mp h).imp (@hx _) (@hy _)
    have d := Finset.disjoint_left.mp dis
    have tx {a} (h : a ∈ x ∪ y) (p : a ∈ t) := (Finset.mem_union.mp h).resolve_right
      (fun q => d p (hy q))
    have uy {a} (h : a ∈ x ∪ y) (p : a ∈ u) := (Finset.mem_union.mp h).resolve_left
      (fun q => d (hx q) p)
    rcases sep (hs hi) (hs hj) (hs hk) e (lift hi) (lift hj) (lift hk) with
      ⟨a,b,c⟩|⟨a,b,c⟩
    · exact px (tx hi a) (tx hj b) (tx hk c) e
    · exact py (uy hi a) (uy hj b) (uy hk c) e
  · rw [Finset.sum_union (dis.mono hx hy)]
    exact eq.trans (add_le_add wx wy)

/-- For a random row, divide the flags into those with lower hit and those
with upper missed. No edge crosses this division. -/
private theorem descend (hw : ∀ i ∈ s, 0 ≤ w i) {r : ℕ} (h : System (r+1) G L s)
    (q : ℝ) (hq : q < 75/256) : available G w s (q / den (r+1)) := by
  induction r generalizing s L q with
  | zero =>
    obtain ⟨t,ht,pt,wt⟩ := first h w
    refine ⟨t,ht,pt,le_trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg hw)) wt⟩
    norm_num [den]
    linarith
  | succ r step =>
    induction s using Finset.strongInductionOn with
    | _ s ih =>
    by_cases hp : 0 < ∑ i ∈ s, w i
    swap
    · refine ⟨∅,Finset.empty_subset _,by simp [Free],?_⟩
      rw [le_antisymm (not_lt.mp hp) (Finset.sum_nonneg hw)]
      simp
    obtain ⟨y,hy,hy'⟩ := exists_between hq
    obtain ⟨a,sub,ha⟩ := h.row hp hy
    let X := keep L s (front a)
    let Y := keep L s (missed a)
    have dx : X ⊆ s := subset _ _ _
    have dy : Y ⊆ s := subset _ _ _
    have dis : Disjoint X Y := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact (kept.mp hj).2 ((show hit a (L i).1 from (kept.mp hi).2).mono (h.dims (dx hi)).1)
    refine combine dx dy dis ?_
      (step (fun _ hi => hw _ (dx hi)) (h.after_cut a dx (fun _ hi => (kept.mp hi).2)) y hy')
      (ih _ sub (fun _ hi => hw _ (dy hi)) (h.sub dy)) ha
    exact fun _ _ _ _ _ _ e => h.separate e

open Target
variable [DecidableEq ι] {x : β → Word ι}

private lemma fixedRank {r : ℕ}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (one : ∀ i ∈ s, single (x i)) (inj : Set.InjOn x s)
    (line : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, G.H i j k → (words ι).H (x i) (x j) (x k))
    (hr : ∀ i ∈ s, (ones (x i)).card = r) :
    available G w s (29296/100000) := by
  let y (i : β) : ι ⊕ Unit → Fin 3 := Sum.elim (x i) (fun _ => 1)
  let a (i : β) : ι ⊕ Unit := if h : i ∈ s then Sum.inl (one i h).choose else Sum.inr ()
  have mark (i) (hi : i ∈ s) (j) : y i j = 2 ↔ j = a i := by
    unfold a
    rw [dite_eq_left hi]
    cases j with
    | inl j => rw [Sum.inl.injEq]; exact (one i hi).choose_spec j
    | inr j => simp [y]
  have cnt (i) (hi : i ∈ s) : (ones (y i)).card = r+1 := by
    rw [← hr i hi]
    simp only [ones,Finset.card_filter,Fintype.sum_sum_type,y]
    simp
  have hs : System (r+1) G (fun i => spaces (y i) (a i)) s := by
    refine ⟨fun i hi => dims (mark i hi) (cnt i hi),?_⟩
    intro i j k hi hj hk e
    by_cases p : x i = x j
    · refine .inl ⟨inj hi hj p,inj hj hk (funext fun t => ?_)⟩
      have h := line i hi j hj k hk e t
      rw [p] at h
      exact (show ∀ a b : Fin 3, C3 a a b → a = b by unfold C3; decide) _ _ h
    refine .inr (edge (mark i hi) (mark j hj) (mark k hk) ?_
      (fun he => p (funext fun t => congrFun he (Sum.inl t)))
      ((cnt i hi).trans (cnt j hj).symm) ((cnt j hj).trans (cnt k hk).symm))
    rintro (t|_)
    · exact line i hi j hj k hk e t
    · exact C3_diag _
  obtain ⟨t,ht,pt,wt⟩ := descend hw hs (29296/100000) (by norm_num)
  refine ⟨t,ht,pt,(mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg hw)).trans wt⟩
  exact le_div_self (by norm_num) (den_pos _) (sub_le_self _ (by positivity))

/-- A single residue class of ternary words with one exceptional letter
has an independent subset of relative weight at least 0.29296. -/
theorem select {b : Fin 3} (hw : ∀ i ∈ s, 0 ≤ w i)
    (one : ∀ i ∈ s, single (x i)) (inj : Set.InjOn x s)
    (line : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, G.H i j k → (words ι).H (x i) (x j) (x k))
    (hr : ∀ i ∈ s, res (x i) = b) : available G w s (29296/100000) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl|⟨d,hd⟩
  · exact ⟨∅,by simp,by simp [Free],by simp⟩
  let p (i) := (ones (x i)).card = (ones (x d)).card
  let t := s.filter p
  let u := s.filter (fun i => ¬p i)
  have dt : t ⊆ s := Finset.filter_subset _ _
  have du : u ⊆ s := Finset.filter_subset _ _
  have su : u ⊂ s := ⟨du,fun h => (Finset.mem_filter.mp (h hd)).2 rfl⟩
  have dis : Disjoint t u := Finset.disjoint_left.mpr fun _ ht hu =>
    (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp ht).2
  refine combine dt du dis ?_ (fixedRank (r := (ones (x d)).card)
    (fun _ hi => hw _ (dt hi)) (fun _ hi => one _ (dt hi)) (inj.mono dt)
    (fun i hi j hj k hk => line i (dt hi) j (dt hj) k (dt hk))
    (fun _ hi => (Finset.mem_filter.mp hi).2))
    (ih u su (fun _ hi => hw _ (du hi)) (fun _ hi => one _ (du hi)) (inj.mono du)
    (fun i hi j hj k hk => line i (du hi) j (du hj) k (du hk)) (fun _ hi => hr _ (du hi))) ?_
  · intro i j k hi hj hk e _ _ _
    have l := line i hi j hj k hk e
    have eq := ranks_equal (one i hi) (one j hj) (one k hk) l ((hr i hi).trans (hr j hj).symm)
    have eq' := ranks_equal (one j hj) (one k hk) (one i hi)
      (fun a => (show ∀ a b c : Fin 3, C3 a b c → C3 b c a by unfold C3; decide) _ _ _ (l a))
      ((hr j hj).trans (hr k hk).symm)
    simp only [t,u,Finset.mem_filter,hi,hj,hk,true_and,p,eq,eq']
    tauto
  · rw [← mul_add,← Finset.sum_union dis,show t ∪ u = s from Finset.filter_union_filter_not_eq ..]

end Shannon.Layer.Active.Selection
