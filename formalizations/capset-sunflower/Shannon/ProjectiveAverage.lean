module

public import Shannon.ProjectiveSplit
public import Shannon.ActiveReduction

@[expose] public section

/-!
# Projecting one-dimensional lowers

A uniform linear map sends any two independent vectors to a uniform
pair. Keep just the pairs in the finite signed construction. Each
retained fiber is independent. Averaging the fiber weights before
valuing their quotient gives a full selector at rank one.
-/

noncomputable section
namespace Shannon.Layer.Active.Projective
open Tensor Target Flags
open scoped Classical BigOperators

/-- Uniform measure pushes forward to uniform measure along a surjective
additive map. Translate each fiber by a preimage of the target shift. -/
theorem mean_onto {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
    (f : A →+ B) (hf : Function.Surjective f) (v : B → ℝ) :
    (𝔼 a, v (f a)) = 𝔼 b, v b := by
  have shift (b : B) : (𝔼 a, v (f a + b)) = 𝔼 a, v (f a) := by
    obtain ⟨u, rfl⟩ := hf b
    exact Fintype.expect_equiv (Equiv.addRight u) _ _ (fun a => by simp)
  have all (a : A) : (𝔼 b, v (f a + b)) = 𝔼 b, v b :=
    Fintype.expect_equiv (Equiv.addLeft (f a)) _ _ (fun _ => rfl)
  simpa only [shift, all, Fintype.expect_const] using
    (Finset.expect_comm Finset.univ Finset.univ (fun b a => v (f a + b)))

variable {E D : Type} [AddCommGroup E] [Module F E] [AddCommGroup D] [Module F D]

/-- Prescribe the two images one at a time, extending the map from the
span of the first vector. -/
theorem project_vectors {x : Label E} (hx : distinct x) (u : Label D) :
    ∃ f : E →ₗ[F] D, Prod.map f f x = u := by
  have hy : x.2 ∉ adjoin ⊥ x.1 := by
    intro h
    rcases cases_mem h with t | ⟨a, ha, e⟩
    · exact hx.2.1 t
    · exact hx.2.2 (by rw [e, show a = 0 from ha, zero_add])
  obtain ⟨f, _, h⟩ := LinearMap.exists_extend_of_notMem
    (0 : (⊥ : Space E) →ₗ[F] D) (show x.1 ∉ (⊥ : Space E) from hx.1) u.1
  obtain ⟨g, hg, e⟩ := (f.domRestrict _).exists_extend_of_notMem hy u.2
  have e' : g x.1 = f x.1 := DFunLike.congr_fun hg ⟨x.1, here ⊥ x.1⟩
  exact ⟨g, Prod.ext (e'.trans h) e⟩

variable {ι : Type} [Fintype ι] [Fintype D]

lemma chance {x : Label (ι → F)} (hx : distinct x) (u : Label D) :
    (𝔼 f : (ι → F) →ₗ[F] D, ind (Prod.map f f x = u)) = 1 / (Fintype.card D : ℝ) ^ 2 := by
  let f : ((ι → F) →ₗ[F] D) →+ Label D :=
    AddMonoidHom.mk' (fun g => Prod.map g g x) (fun _ _ => rfl)
  refine (mean_onto f (fun y => project_vectors hx y) (fun y => ind (y = u))).trans ?_
  rw [Finset.expect_eq_sum_div_card, Finset.sum_eq_single u]
  · simp [ind, Label, Fintype.card_prod, pow_two]
  · exact fun y _ hy => by simp [ind, hy]
  · simp

variable {T : Graph} {V : Global T} {β : Type} {G : Model β} {s : Finset β}
   {L : β → Flag (ι → F)} {w : β → ℝ}

private lemma average (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i)
    (t : Finset (Label D)) (ht : ∀ a ∈ t, distinct a) [Nonempty t] :
    value V (flags D) t / (Fintype.card D : ℝ) ^ 2 * (∑ i ∈ s, w i) ≤ cost V G w s := by
  choose u hu using fun i : s => choose_basis (h.dims i.property)
  let M := block G s
  let v (i : s) := w i.val
  let Γ := (ι → F) →ₗ[F] D
  let r (f : Γ) (i : s) := Prod.map f f (u i)
  let group (f : Γ) (a : t) := Finset.univ.filter (fun i => r f i = a.val)
  let W (f : Γ) (a : t) := ∑ i ∈ group f a, v i
  have pos (i : s) : 0 ≤ v i := hw _
  have nn (f : Γ) (a : t) : 0 ≤ W f a := Finset.sum_nonneg fun i _ => pos i
  have reads (f : Γ) (i j k : s) (e : M.H i j k) :
      (i = j ∧ j = k) ∨ link (r f i) (r f j) (r f k) := by
    rcases h.edges i.property j.property k.property e with ⟨p, q⟩ | e | e
    · exact .inl ⟨Subtype.ext p, Subtype.ext q⟩
    · exact .inr ((of_edge (hu i) (hu j) (hu k) e).map f.toAddMonoidHom)
    have d := (of_edge (hu i) (hu k) (hu j) e).map f.toAddMonoidHom
    rcases d with ⟨p, q, d⟩ | d | d
    · exact .inr (.inl ⟨q, p, by rw [add_right_comm]; exact d⟩)
    · exact .inr (.inr (.inr d))
    · exact .inr (.inr (.inl d))
  have bound (f : Γ) : (block (flags D) t).price V (W f) ≤ cost V G w s := by
    change _ ≤ M.price V v
    rw [← cost_univ V M v]
    apply quotient V M v _ _ (group f) _ pos (fun _ => Finset.subset_univ _)
    · intro a b c i j k hi hj hk e
      have q : (flags D).H (r f i) (r f j) (r f k) := by
        rcases reads f i j k e with ⟨rfl, rfl⟩ | d
        · exact (flags _).diag _
        · exact .inr d
      rwa [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2,
        (Finset.mem_filter.mp hk).2] at q
    · intro a
      unfold W
      rw [← Finset.sum_coe_sort]
      apply free V _ _ (fun _ => pos _)
      intro i j k e
      rcases reads f i j k e with p | d
      · exact ⟨Subtype.ext p.1, Subtype.ext p.2⟩
      rw [(Finset.mem_filter.mp i.property).2, (Finset.mem_filter.mp j.property).2,
        (Finset.mem_filter.mp k.property).2] at d
      exact ((ht a a.property).irrefl d).elim
  let m := (∑ i ∈ s, w i) / (Fintype.card D : ℝ) ^ 2
  have avg (a : t) : (𝔼 f, W f a) = m := by
    have e (f : Γ) : W f a = ∑ i : s, ind (r f i = a.val) * v i := by
      simp [W, group, Finset.sum_filter, ind, ite_mul]
    simp_rw [e, Finset.expect_sum_comm, ← Finset.expect_mul]
    simp_rw [show ∀ i, (𝔼 f, ind (r f i = a.val)) = 1 / (Fintype.card D : ℝ) ^ 2 from
      fun i => chance (hu i).distinct a.val]
    rw [← Finset.mul_sum]
    unfold v m
    rw [Finset.sum_coe_sort, one_div, div_eq_inv_mul]
  have pm := price_mean V (block (flags D) t) W nn
  have hm : 0 ≤ m := div_nonneg (Finset.sum_nonneg fun i _ => hw i) (sq_nonneg _)
  rw [show (fun a => 𝔼 f, W f a) = fun _ : t => m * 1 by simp [avg],
    Model.scale _ V _ hm] at pm
  refine le_trans ?_ (pm.trans ((mean_le bound).trans (Fintype.expect_const _).le))
  change _ ≤ m * value V (flags D) t
  unfold m
  exact le_of_eq (by ring)

theorem select (V : Global T) (ι : Type) [Fintype ι] (E : Type)
    [AddCommGroup E] [Module F E] [Fintype E] [Nontrivial E] :
    Valued (E := ι → F) (γ := Unit) V 1 (fun _ _ => True)
      (rays V E / (Fintype.card (F × E) : ℝ) ^ 2) := by
  intro β G L s w h hw
  have eq : keep L s (fun _ => True) = s := by simp [keep]
  simp only [eq, Fintype.expect_const]
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have : Nonempty (domain E) :=
    ⟨⟨((0, x), 1, 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [valid, distinct, hx]⟩⟩⟩
  exact average h hw (domain E) (fun _ h => (Finset.mem_filter.mp h).2.2)

end Shannon.Layer.Active.Projective
