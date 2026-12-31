module

public import Shannon.NormalRows

@[expose] public section

/-!
# Value retained on equal lower and upper images

The increment assigned to a draw of the rows is uniform in the
attached set. Thus the flags missed by a row can be priced after
the successful cuts, even when those cuts use the same later rows.
-/

noncomputable section
namespace Shannon.Layer.Active.Normal
open Tensor Target Flags Projective
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E D β : Type} [AddCommGroup E] [Module F E] [Finite E]
  [AddCommGroup D] [Module F D] [Fintype D] {G : Model β}
  {L : β → Flag E} {s t r : Finset β} {w : β → ℝ} {V : Global cap}
  {X Y Z : Flag E} {d : ℕ} {A : D →ₗ[F] Form E} {p q u : D}

def Payment (V : Global cap) (G : Model β) (w : β → ℝ)
    (E D : Type) [AddCommGroup E] [Module F E] [Finite E]
    [AddCommGroup D] [Module F D] [Fintype D] (z : ℕ → ℝ) :=
  ∀ {d} {L : β → Flag E} {s}, System d G L s →
    ∃ k : (D →ₗ[F] Form E) → ℝ, z d * (∑ i ∈ s, w i) ≤ 𝔼 A, k A ∧
      ∀ A ⦃t⦄, Attached G L s t →
        cost V G w t + k A ≤ cost V G w (keep L s (flat A) ∪ t)

def evolve (z : ℕ → ℝ) (d : ℕ) :=
  (1-1/2^d)*z (d-1) + 1/2^(d+1)*z d

variable {z : ℕ → ℝ}

private lemma first (h : Payment V G w E D z) (f : System d G L s) (a : Form E) :
    ∃ k : (D →ₗ[F] Form E) → ℝ, z (d-1) * (∑ i ∈ keep L s (front a), w i) ≤ 𝔼 A, k A ∧
      ∀ A ⦃t⦄, Attached G L s t →
        cost V G w t + k A ≤ cost V G w
          (keep (fun i => cut a (L i)) (keep L s (front a)) (flat A) ∪ t) := by
  obtain _|d := d
  · have e : keep L s (front a) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi,ha⟩ := kept.mp hi
      apply ha
      rw [Submodule.finrank_eq_zero.mp (f.dims hi).2.1]
      exact bot_le
    exact ⟨fun _ => 0,by simp [e],fun _ _ _ => by rw [add_zero]; exact cost_mono _ _ _ Finset.subset_union_right⟩
  have sub := subset L s (front a)
  obtain ⟨k,hk,p⟩ := h (f.after_cut a sub (fun _ hi => (kept.mp hi).2))
  exact ⟨k,hk,fun A _ e => p A ((e.sub sub).cut a)⟩

omit [Finite E] in
private lemma shrink (h : Attached G L s t) (p : r ⊆ t) : Attached G L s r :=
  ⟨h.dis.mono_right p,fun _ _ _ x y z e => h.pair x (p y)
    (Finset.union_subset_union Finset.Subset.rfl p z) e⟩

lemma payment_step (g : Symm G) (h : Payment V G w E D z) :
    Payment V G w E (F × D) (evolve z) := by
  intro d L s f
  choose k hk x using fun a => first h f a
  choose l hl y using fun a => h (f.sub (subset L s (missed a)))
  let charge (B : F × D →ₗ[F] Form E) :=
    let a := B (1,0)
    let A := B.comp (LinearMap.inr F F D)
    k a A + l a A
  have eq (a : Form E) (A : D →ₗ[F] Form E) : charge (prepend a A) = k a A + l a A := by
    simp [charge,prepend]
  refine ⟨charge,?_,?_⟩
  · rw [average]
    simp_rw [eq,Finset.expect_add_distrib]
    have r := mean_le hk
    have t := mean_le hl
    rw [← Finset.mul_expect,mass_mean w L s front
      (fun _ hi => prob_hit (f.dims hi).2.1)] at r
    rw [← Finset.mul_expect,mass_mean w L s missed
      (fun _ hi => prob_miss (f.dims hi).2.2)] at t
    apply le_trans _ (add_le_add r t)
    unfold evolve
    exact le_of_eq (by ring)
  intro B t p
  let a := B (1,0)
  let A := B.comp (LinearMap.inr F F D)
  have eb : B = prepend a A := by
    have r : B.comp (LinearMap.inl F F D) = LinearMap.id.smulRight a := by
      apply LinearMap.ext
      intro c
      change B (c,0) = c • B (1,0)
      rw [← map_smul]
      simp
    rw [prepend,← r]
    exact (LinearMap.coprod_comp_inl_inr B).symm
  let u := keep (fun i => cut a (L i)) (keep L s (front a)) (flat A)
  have q : Attached G L (keep L s (missed a)) (u ∪ t) :=
    shrink (p.tail f g a) (Finset.union_subset_union_left (subset _ _ _))
  rw [eb,eq,← add_assoc]
  refine (add_le_add (x a A p) le_rfl).trans ((y a A q).trans (cost_mono _ _ _ ?_))
  intro i hi
  rcases Finset.mem_union.mp hi with m|m
  · obtain ⟨r,v⟩ := kept.mp m
    obtain ⟨si,m⟩ := kept.mp r
    exact Finset.mem_union_left _ (kept.mpr ⟨si,flat_missed m (f.dims si).1 v⟩)
  rcases Finset.mem_union.mp m with m|m
  · obtain ⟨r,v⟩ := kept.mp m
    obtain ⟨si,m⟩ := kept.mp r
    exact Finset.mem_union_left _ (kept.mpr ⟨si,flat_front m (f.dims si).1 v⟩)
  exact Finset.mem_union_right _ m

def Charge (V : Global cap) (G : Model β) (w : β → ℝ) (E : Type)
    [AddCommGroup E] [Module F E] [Finite E] (d : ℕ) (c : ℝ) :=
  ∀ ⦃L : β → Flag E⦄ ⦃s t⦄, System d G L s → Attached G L s t →
    cost V G w t + c * (∑ i ∈ s, w i) ≤ cost V G w (s ∪ t)

lemma empty (h : ∀ d, Charge V G w E d (z d)) :
    Payment V G w E (Fin 0 → F) z := by
  intro d L s f
  refine ⟨fun _ => z d * ∑ i ∈ s, w i,by simp,?_⟩
  intro A t p
  refine (h d f p).trans (cost_mono _ _ _ (Finset.union_subset_union_left ?_))
  intro i hi
  refine kept.mpr ⟨hi,fun u _ => ?_⟩
  rw [Subsingleton.elim u 0,map_zero]
  exact fun e => e (by simp)

end Shannon.Layer.Active.Normal
