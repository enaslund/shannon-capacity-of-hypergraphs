module

public import Shannon.RankPlane
public import Shannon.ActiveLayer
public import Shannon.FlagCut

@[expose] public section

/-!
# Independent selections by cutting to rank two

Projecting a plane and an extension into seven binary coordinates
retains 764,512 of 2,097,152 triples. Cutting all higher ranks to two
costs a factor of at most 8/7. Two common padding axes let us use
the same argument at every initial rank.
-/

noncomputable section
namespace Shannon.Layer.Active.Selection
open Tensor Flags Projective
open scoped Classical BigOperators

variable {ι β : Type} [Fintype ι] {G : Model β} {s : Finset β}
  {L : β → Flag (ι → F)} {w : β → ℝ}

def Free (G : Model β) (s : Finset β) :=
  ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s → G.H i j k → i = j ∧ j = k

def available (G : Model β) (w : β → ℝ) (s : Finset β) (r : ℝ) :=
  ∃ t ⊆ s, Free G t ∧ r * (∑ i ∈ s, w i) ≤ ∑ i ∈ t, w i

/-- Some projection retains at least the average weight. -/
theorem second (h : System 2 G L s) (w : β → ℝ) : available G w s (23891 / 65536) := by
  let A := (ι → F) →ₗ[F] Seven.Vector
  let v (f : A) := ∑ i ∈ s, ind (accepts f (L i)) * w i
  have av : 𝔼 f, v f = 23891 / 65536 * ∑ i ∈ s, w i := by
    unfold v
    rw [Finset.expect_sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by
      rw [← Finset.expect_mul, density (h.dims hi)]
  obtain ⟨f, _, hf⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  refine ⟨s.filter (fun i => accepts f (L i)), Finset.filter_subset _ _, ?_, ?_⟩
  · intro i j k hi hj hk e
    obtain ⟨hi, a⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, b⟩ := Finset.mem_filter.mp hj
    obtain ⟨hk, c⟩ := Finset.mem_filter.mp hk
    rcases h.edges hi hj hk e with g | g | g
    · exact g
    · exact (avoids (h.dims hi) (h.dims hj) (h.dims hk) a b c g).elim
    · exact (avoids (h.dims hi) (h.dims hk) (h.dims hj) a c b g).elim
  · rw [← av]
    refine (Finset.expect_le Finset.univ_nonempty hf).trans ?_
    simp [v, Finset.sum_filter, ind, ite_mul]

lemma combine {t u : Finset β} {a b c : ℝ}
    (ht : t ⊆ s) (hu : u ⊆ s) (dis : Disjoint t u)
    (sep : ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s → G.H i j k →
      (i ∈ t ∨ i ∈ u) → (j ∈ t ∨ j ∈ u) → (k ∈ t ∨ k ∈ u) →
      (i ∈ t ∧ j ∈ t ∧ k ∈ t) ∨ (i ∈ u ∧ j ∈ u ∧ k ∈ u))
    (bt : available G w t a) (bu : available G w u b)
    (eq : c * ∑ i ∈ s, w i ≤ a * ∑ i ∈ t, w i + b * ∑ i ∈ u, w i) :
    available G w s c := by
  obtain ⟨x, hx, px, wx⟩ := bt
  obtain ⟨y, hy, py, wy⟩ := bu
  refine ⟨x ∪ y, Finset.union_subset (hx.trans ht) (hy.trans hu), ?_, ?_⟩
  · intro i j k hi hj hk e
    have hs := Finset.union_subset (hx.trans ht) (hy.trans hu)
    have lift {a} (h : a ∈ x ∪ y) := (Finset.mem_union.mp h).imp (@hx _) (@hy _)
    have d := Finset.disjoint_left.mp dis
    have tx {a} (h : a ∈ x ∪ y) (p : a ∈ t) := (Finset.mem_union.mp h).resolve_right
      (fun q => d p (hy q))
    have uy {a} (h : a ∈ x ∪ y) (p : a ∈ u) := (Finset.mem_union.mp h).resolve_left
      (fun q => d (hx q) p)
    rcases sep (hs hi) (hs hj) (hs hk) e (lift hi) (lift hj) (lift hk) with
      ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact px (tx hi a) (tx hj b) (tx hk c) e
    · exact py (uy hi a) (uy hj b) (uy hk c) e
  · rw [Finset.sum_union (dis.mono hx hy)]
    exact eq.trans (add_le_add wx wy)

/-- A hit lowers the rank. A miss leaves a smaller system of the same rank.
The exact coefficient at rank two is (23891/65536) · den 2 = 167237/524288. -/
private theorem descend {r : ℕ} (h : System (r + 2) G L s) (w : β → ℝ) :
    available G w s (167237 / 524288 / den (r + 2)) := by
  induction r generalizing s L with
  | zero =>
    convert second h w using 1
    norm_num [den]
  | succ r step =>
    induction s using Finset.strongInductionOn with
    | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, by simp, by simp [Free], by simp⟩
    obtain ⟨a, sub, ha⟩ := h.row hs w (167237 / 524288)
    have dx := subset L s (front a)
    refine combine dx sub.1 (h.disjoint a) ?_
      (step (h.after_cut a dx (fun _ hi => (kept.mp hi).2)))
      (ih _ sub (h.sub sub.1)) ha
    exact fun _ _ _ _ _ _ e => h.separate e

open Target
variable [DecidableEq ι] {x : β → Word ι}

private lemma fixedRank {r : ℕ}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (one : ∀ i ∈ s, single (x i)) (inj : Set.InjOn x s)
    (line : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, G.H i j k → (words ι).H (x i) (x j) (x k))
    (hr : ∀ i ∈ s, (ones (x i)).card = r) :
    available G w s (167237 / 524288) := by
  let y (i : β) : ι ⊕ Fin 2 → Fin 3 := Sum.elim (x i) (fun _ => 1)
  let a (i : β) : ι ⊕ Fin 2 := if h : i ∈ s then Sum.inl (one i h).choose else Sum.inr 0
  have mark (i) (hi : i ∈ s) (j) : y i j = 2 ↔ j = a i := by
    unfold a
    rw [dite_eq_left hi]
    cases j with
    | inl j => rw [Sum.inl.injEq]; exact (one i hi).choose_spec j
    | inr j => simp [y]
  have cnt (i) (hi : i ∈ s) : (ones (y i)).card = r + 2 := by
    rw [← hr i hi]
    simp only [ones, Finset.card_filter, Fintype.sum_sum_type, y, Fin.sum_univ_two]
    simp
    exact (Finset.card_filter _ _).symm
  have hs : System (r + 2) G (fun i => spaces (y i) (a i)) s := by
    refine ⟨fun i hi => dims (mark i hi) (cnt i hi), ?_⟩
    intro i j k hi hj hk e
    by_cases p : x i = x j
    · refine .inl ⟨inj hi hj p, inj hj hk (funext fun t => ?_)⟩
      have h := line i hi j hj k hk e t
      rw [p] at h
      exact (show ∀ a b : Fin 3, C3 a a b → a = b by unfold C3; decide) _ _ h
    refine .inr (edge (mark i hi) (mark j hj) (mark k hk) ?_
      (fun he => p (funext fun t => congrFun he (Sum.inl t)))
      ((cnt i hi).trans (cnt j hj).symm) ((cnt j hj).trans (cnt k hk).symm))
    rintro (t | _)
    · exact line i hi j hj k hk e t
    · exact C3_diag _
  obtain ⟨t, ht, pt, wt⟩ := descend hs w
  refine ⟨t, ht, pt, (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg hw)).trans wt⟩
  exact le_div_self (by norm_num) (den_pos _) (sub_le_self _ (by positivity))

/-- A single residue class of ternary words with one exceptional letter
has an independent subset of relative weight at least 167237/524288. -/
theorem select {b : Fin 3} (hw : ∀ i ∈ s, 0 ≤ w i)
    (one : ∀ i ∈ s, single (x i)) (inj : Set.InjOn x s)
    (line : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, G.H i j k → (words ι).H (x i) (x j) (x k))
    (hr : ∀ i ∈ s, res (x i) = b) : available G w s (167237 / 524288) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
  · exact ⟨∅, by simp, by simp [Free], by simp⟩
  let p (i) := (ones (x i)).card = (ones (x d)).card
  let t := s.filter p
  let u := s.filter (fun i => ¬p i)
  have dt : t ⊆ s := Finset.filter_subset _ _
  have du : u ⊆ s := Finset.filter_subset _ _
  have su : u ⊂ s := ⟨du, fun h => (Finset.mem_filter.mp (h hd)).2 rfl⟩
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
    simp only [t, u, Finset.mem_filter, hi, hj, hk, true_and, p, eq, eq']
    tauto
  · rw [← mul_add, ← Finset.sum_union dis, show t ∪ u = s from Finset.filter_union_filter_not_eq ..]

end Shannon.Layer.Active.Selection
