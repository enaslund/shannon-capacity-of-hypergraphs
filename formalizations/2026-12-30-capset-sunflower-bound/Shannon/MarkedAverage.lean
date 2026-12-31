module

public import Shannon.MarkedValue
public import Shannon.MarkedSlope
public import Shannon.ShortArms

@[expose] public section

/-!
# The marked row estimate

The credit per mark is the common rate times the probability that the
row is nonzero on its lower space. A ray deposits credit at the center.
Full images contribute recursively at each of the two arms.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u r : Finset β} {w : β → ℝ}
  {V : Global cap} {d : ℕ} {o : Option ℕ}
  {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → Space E → Prop} {p v g : ℝ}


def MarkBound (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (o : Option ℕ) (V : Global cap) (d : ℕ) (g : ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s m : Finset β⦄ ⦃w : β → ℝ⦄,
    Marked d G L s m → Scope o G L s → (∀ i, 0 ≤ w i) →
      g * (∑ i ∈ s, w i) + rate V * (1-1/2^d) * (∑ i ∈ m, w i) ≤
        𝔼 a, cost V G w (selected L s m a)

lemma MarkBound.initial (E : Type) [AddCommGroup E] [Module F E] [Finite E] (V : Global cap) :
    MarkBound E o V 0 (1/2) := by
  intro β G L s m w h _ hw
  simp only [pow_zero,div_one,sub_self,mul_zero,zero_mul,add_zero]
  exact (Active.initial E V h.flags hw).trans
    (mean_le fun _ => cost_mono _ _ _ Finset.subset_union_left)

lemma MarkBound.bound (h : MarkBound E o V d g) : ScopedValue (E := E) o V d hit g := by
  intro β G L s w f chart hw
  unfold LocalValue
  have a : Marked d G L s ∅ :=
    ⟨f,fun _ _ hi => by simp at hi,fun _ hi => by simp at hi,fun _ _ _ hi => by simp at hi⟩
  simpa only [Finset.sum_empty,mul_zero,add_zero,selected,keep,Finset.filter_empty,
    Finset.union_empty,active] using h a chart hw

lemma MarkBound.weaken (h : MarkBound E o V d g) (e : v ≤ g) : MarkBound E o V d v := by
  intro β G L s m w f chart hw
  exact (add_le_add (mul_le_mul_of_nonneg_right e
    (Finset.sum_nonneg fun i (_ : i ∈ s) => hw i)) le_rfl).trans (h f chart hw)

lemma Marked.ray_average (h : Marked (d+1) G L s m) (w : β → ℝ) :
    let x : ℝ := 1/2^(d+1)
    𝔼 a, 𝔼 b, 𝔼 _c : γ, ∑ i ∈ keep L m (Ray a b), w i =
      2*x*(1-x)*(∑ i ∈ m, w i) := by
  intro x
  apply mass_three w L m (fun a b (_ : γ) => Ray a b)
  intro i hi
  have eq (a b : Form E) :
      ind (Ray a b (L i)) = ind (hit a (L i).1) * ind (¬hit b (L i).1) +
        ind (¬hit a (L i).1) * ind (hit b (L i).1) := by
    by_cases ha : hit a (L i).1 <;> by_cases hb : hit b (L i).1 <;> simp [ind,Ray,ha,hb]
  simp_rw [Fintype.expect_const,eq,Finset.expect_add_distrib,← Fintype.expect_mul_expect,
    prob_hit (h.dim hi),prob_miss (h.dim hi)]
  unfold x
  ring

lemma Marked.high_average (h : Marked (d+1) G L s m) (p : Scope o G L s) (hw : ∀ i, 0 ≤ w i)
    (hg : MarkBound E o V d g) :
    let x : ℝ := 1/2^(d+1)
    (1-x)*g*(∑ i ∈ s, w i) + (1-x)*(1-2*x)*rate V*(∑ i ∈ m, w i) ≤
      𝔼 a, 𝔼 b, cost V G w (highPiece L s m a b) := by
  intro x
  let f (a : Form E) (X : Flag E) := hit a X.1
  have ma : 𝔼 a, ∑ i ∈ keep L s (f a), w i = (1-x)*(∑ i ∈ s, w i) :=
    mass_mean w L s f fun _ hi => prob_hit (h.flags.dims hi).2.1
  have mb : 𝔼 a, ∑ i ∈ keep L m (f a), w i = (1-x)*(∑ i ∈ m, w i) :=
    mass_mean w L m f fun _ hi => prob_hit (h.dim hi)
  rw [show 2*x = 1/2^d by unfold x; rw [pow_succ]; ring]
  refine le_trans (b := g * (𝔼 a, ∑ i ∈ keep L s (f a), w i) +
      rate V * (1-1/2^d) * (𝔼 a, ∑ i ∈ keep L m (f a), w i))
    (by rw [ma,mb]; exact le_of_eq (by ring)) ?_
  rw [Finset.mul_expect,Finset.mul_expect,← Finset.expect_add_distrib]
  refine mean_le fun a => (hg (h.cut a)
    (p.front h.flags a (subset _ _ _) (fun _ hi => (kept.mp hi).2)) hw).trans (mean_le fun b => cost_mono _ _ _ ?_)
  intro i hi
  rcases Finset.mem_union.mp hi with hi|hi
  · obtain ⟨hi,hb⟩ := kept.mp hi
    exact Finset.mem_union_left _ (kept.mpr ⟨(kept.mp hi).1,(kept.mp hi).2,hb⟩)
  · obtain ⟨hi,hb⟩ := kept.mp hi
    exact Finset.mem_union_right _ (kept.mpr ⟨(kept.mp hi).1,(kept.mp hi).2,hb⟩)

lemma Marked.arm_average (h : Marked (d+1) G L s m) (p : Scope o G L s) (hw : ∀ i, 0 ≤ w i)
    (hg : MarkBound E o V d g) (hv : LowValue o V d χ v) :
    let x : ℝ := 1/2^(d+1)
    (∑ i ∈ s, w i)*((1-x)*(g+x*v/2)) + (∑ i ∈ m, w i)*((1-x)*(1-2*x)*rate V) ≤
      𝔼 a, 𝔼 b, 𝔼 c, markedArm V G w L s m a b (χ c) := by
  intro x
  simp_rw [markedArm,Finset.expect_add_distrib,Fintype.expect_const]
  exact le_trans (by unfold x; ring_nf; exact le_rfl)
    (add_le_add (h.high_average p hw hg) (hv h.flags p hw))

end Shannon.Layer.Active
