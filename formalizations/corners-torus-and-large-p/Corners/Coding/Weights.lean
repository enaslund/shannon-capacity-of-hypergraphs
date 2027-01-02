module

public import Corners.Coding.Prune

/-!
# Trial probabilities and list sizes

An upper bound for the total mass over distinct labels suffices.
Labels need not have finite range and no conditioning on null events is used.
-/

@[expose] public section
noncomputable section
namespace Corners.Coding
open Finset
open scoped Classical

variable {I U V W J : Type}

structure SubProb (f : V → ℝ) : Prop where
  nn : ∀ y, 0 ≤ f y
  bound : ∀ s : Finset V, ∑ y ∈ s, f y ≤ 1

variable {f : V → ℝ}

lemma SubProb.le_one (h : SubProb f) (y : V) : f y ≤ 1 := by
  simpa using h.bound {y}

theorem SubProb.pi [Fintype J] {T : J → Type} {g : ∀ j, T j → ℝ}
    (hg : ∀ j, SubProb (g j)) :
    SubProb (fun x : ∀ j, T j => ∏ j, g j (x j)) := by
  refine ⟨fun x => prod_nonneg fun j _ => (hg j).nn _, ?_⟩
  intro s
  let t j := s.image (fun x => x j)
  have sub : s ⊆ Fintype.piFinset t :=
    fun x hx => Fintype.mem_piFinset.mpr fun j => mem_image_of_mem (fun x => x j) hx
  apply (sum_le_sum_of_subset_of_nonneg sub
    (fun x _ _ => prod_nonneg fun j _ => (hg j).nn _)).trans
  rw [← prod_univ_sum]
  exact prod_le_one₀ (fun j _ => sum_nonneg fun _ _ => (hg j).nn _) (fun j _ => (hg j).bound _)

theorem SubProb.prod {g : W → ℝ} (hf : SubProb f) (hg : SubProb g) :
    SubProb (fun z : V × W => f z.1 * g z.2) := by
  refine ⟨fun z => mul_nonneg (hf.nn _) (hg.nn _),?_⟩
  intro s
  have sub : s ⊆ (s.image Prod.fst) ×ˢ (s.image Prod.snd) :=
    fun x hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => mul_nonneg (hf.nn _) (hg.nn _))).trans
  rw [sum_product]
  simp_rw [← mul_sum,← sum_mul]
  exact (mul_le_of_le_one_left (sum_nonneg fun _ _ => hg.nn _) (hf.bound _)).trans (hg.bound _)

/-- Trial probabilities for Y when X is known. -/
def Cost (X : I → U) (Y : I → V) (w : I → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ i, ∃ f : V → ℝ, SubProb f ∧ ∀ j, X j = X i → w j ≤ f (Y j)

variable {X : I → U} {Y : I → V} {w : I → ℝ}

lemma Cost.le_one (h : Cost X Y w) (i : I) : w i ≤ 1 := by
  obtain ⟨f,hf,he⟩ := h.2 i
  exact (he i rfl).trans (hf.le_one _)

lemma Cost.card (h : Cost X Y w) {s : Finset I} {b : ℝ} (hb : ∀ j ∈ s, b ≤ w j)
    (i : I) : ((choices s X Y i).card:ℝ) * b ≤ 1 := by
  obtain ⟨f,hf,he⟩ := h.2 i
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (hf.bound (choices s X Y i))
  apply sum_le_sum
  intro y hy
  obtain ⟨j,hj,hji,rfl⟩ := mem_choices.mp hy
  exact (hb j hj).trans (he j hji)

lemma Cost.pre {K T : Type} (h : Cost X Y w) (a : K → I) {Z : K → T}
    (hz : ∀ j i, Z j = Z i → X (a j) = X (a i)) :
    Cost Z (fun j => Y (a j)) (fun j => w (a j)) := by
  refine ⟨fun j => h.1 _,fun i => ?_⟩
  obtain ⟨f,hf,he⟩ := h.2 (a i)
  exact ⟨f,hf,fun j hj => he _ (hz j i hj)⟩

theorem Cost.pi [Fintype J] {T A B : J → Type} {X : ∀ j, T j → A j}
    {Y : ∀ j, T j → B j} {w : ∀ j, T j → ℝ}
    (h : ∀ j, Cost (X j) (Y j) (w j)) :
    Cost (fun i : ∀ j, T j => fun j => X j (i j))
      (fun i => fun j => Y j (i j)) (fun i => ∏ j, w j (i j)) := by
  refine ⟨fun i => prod_nonneg fun j _ => (h j).1 _, fun i => ?_⟩
  choose f hf he using fun j => (h j).2 (i j)
  exact ⟨_,SubProb.pi hf,fun u hu => prod_le_prod₀ (fun j _ => (h j).1 _)
    (fun j _ => he _ _ (congrFun hu j))⟩

end Corners.Coding
