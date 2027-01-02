module

public import SevaLev.Weighted
public import SevaLev.Block

/-!
# Substitution of weighted codes

Fix an outer word. For each letter choose one inner code on precisely
the coordinates occupied by that letter. The choices are independent,
so their masses multiply. Finally take the disjoint union over the
outer code.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lev.Supports

variable {α β : Type} [Fintype β] {H : Weak α} {Q : Weak β}
  {u : α → ℝ} {w : β → ℝ} {p : α → Prop} {P : β → α → Prop} {r s : ℝ}

private lemma fill_word {T : Type} [Fintype T] (v : T → β) {c : β → ℝ}
    (hc : ∀ i, 0 < c i) (hw : ∀ i, 0 ≤ w i)
    (codes : ∀ i (A : Type) [Fintype A],
      ∃ b : Codebook H (P i) A, c i * w i ^ Fintype.card A ≤ mass u b.word) :
    ∃ b : Codebook H (fun _ => True) T, (∀ i t, P (v t) (b.word i t)) ∧
      (∏ j, c j) * (∏ t, w (v t)) ≤ mass u b.word := by
  classical
  let D (j : β) := {t // v t = j}
  choose B hB using (fun j => codes j (D j))
  let I := ∀ j, (B j).ι
  let g (i : I) (t : T) := (B (v t)).word (i (v t)) ⟨t, rfl⟩
  have read (i : I) (j) (t : D j) : g i t.val = (B j).word (i j) t := by
    rcases t with ⟨t, rfl⟩
    rfl
  refine ⟨⟨I, g, ?_, fun _ _ => trivial⟩, fun i t => (B (v t)).inside _ _, ?_⟩
  · intro a b d h
    have key (j) := (B j).code (a j) (b j) (d j) fun t => by
      simpa only [read _ j t] using h t.val
    exact ⟨funext fun j => (key j).1, funext fun j => (key j).2⟩
  · have weights : ∏ t, w (v t) = ∏ j, w j ^ Fintype.card (D j) := by
      rw [← Fintype.prod_fiberwise v (fun t => w (v t))]
      apply Finset.prod_congr rfl
      intro j _
      simp only [D, fun t : {t // v t = j} => t.property, Finset.prod_const, Finset.card_univ]
    rw [weights, ← Finset.prod_mul_distrib]
    refine (Finset.prod_le_prod₀ (fun i _ => mul_nonneg (hc i).le (pow_nonneg (hw i) _))
      (fun i _ => hB i)).trans_eq ?_
    unfold mass
    rw [Fintype.prod_sum (fun j i => ∏ t, u ((B j).word i t))]
    apply Finset.sum_congr rfl
    intro i _
    change _ = ∏ t, u (g i t)
    rw [← Fintype.prod_fiberwise v (fun t => u (g i t))]
    exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun t _ =>
      congrArg u (read i j t).symm

/-- A weak triple across the parts must project to a weak triple of indices. -/
lemma substitute (index : WeightedRate Q w r) (inner : ∀ i, Supports H u (P i) (w i))
    (inc : ∀ i x, P i x → p x)
    (proj : ∀ i j k x y z, P i x → P j y → P k z → H x y z → Q i j k) :
    Supports H u p r := by
  classical
  choose c hc codes using (fun i => (inner i).2)
  obtain ⟨hr, d, hd, outer⟩ := index
  have hprod := Finset.prod_pos (s := Finset.univ) (fun i _ => hc i)
  refine ⟨hr, (∏ i, c i) * d, mul_pos hprod hd, fun T _ => ?_⟩
  obtain ⟨a, ha⟩ := outer T
  choose B hB hmass using (fun i => fill_word (a.word i) hc (fun i => (inner i).1) codes)
  refine ⟨⟨Σ i, (B i).ι, fun i => (B i.1).word i.2, ?_,
    fun i t => inc _ _ (hB i.1 i.2 t)⟩, ?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ h
    obtain ⟨rfl,rfl⟩ := a.code i j k fun t =>
      proj _ _ _ _ _ _ (hB i x t) (hB j y t) (hB k z t) (h t)
    obtain ⟨rfl,rfl⟩ := (B i).code x y z h
    exact ⟨rfl,rfl⟩
  · rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left ha hprod.le).trans ?_
    rw [mass, mass, Fintype.sum_sigma, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hmass i

lemma uniform (index : Rate Q s) (inner : ∀ i, Supports H u (P i) r)
    (inc : ∀ i x, P i x → p x)
    (proj : ∀ i j k x y z, P i x → P j y → P k z → H x y z → Q i j k)
    (hr : 0 ≤ r) : Supports H u p (r * s) := by
  have h := index.scale hr
  simp only [mul_one] at h
  exact substitute h inner inc proj

/-- When triples never cross parts, every index word can be used. -/
lemma fibers (inner : ∀ i, Supports H u (P i) (w i)) (inc : ∀ i x, P i x → p x)
    (proj : ∀ i j k x y z, P i x → P j y → P k z → H x y z → i = j ∧ j = k) :
    Supports H u p (∑ i, w i) := by
  classical
  refine substitute (Q := fun i j k => i = j ∧ j = k) ?_ inner inc proj
  refine ⟨Finset.sum_nonneg fun i _ => (inner i).1, 1, one_pos, fun T _ =>
    ⟨⟨T → β, id, ?_, fun _ _ => trivial⟩, ?_⟩⟩
  · exact fun _ _ _ h => ⟨funext fun t => (h t).1, funext fun t => (h t).2⟩
  · rw [one_mul]
    exact (all_words (T := T) w).symm.le

lemma pair {H : Weak F} (h : Rate H r) : Rate (paired H) (r^2) := by
  rw [sq]
  refine uniform h (P := fun i x => x.1 = i) ?_ (fun _ _ _ => trivial) ?_ h.1
  · exact fun i => h.embed (fun t => (i,t)) (fun _ _ => rfl)
      (fun _ _ _ _ _ _ e => e.2) (fun _ _ => rfl)
  · rintro _ _ _ x y z rfl rfl rfl e
    exact e.1

end Shannon.Lev.Supports
