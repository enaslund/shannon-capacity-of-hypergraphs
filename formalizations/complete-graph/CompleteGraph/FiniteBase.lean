module

public import CompleteGraph.RealLimit
public import CompleteGraph.JointLimit

/-!
# Finite families on an arbitrary ground type

The bound on indexed families over finite ground sets is equivalent, with
the same base, to the threshold for a three-petal sunflower in a finite
collection of finite sets. Only the finite union needs to be relabelled.
-/

public section
namespace Shannon.Complete
open scoped Classical
open Filter Finset

/-- The usual sunflower threshold. The ground type may itself be infinite. -/
def SunflowerBound (b : ℝ) : Prop :=
  ∀ (r : ℕ) (α : Type) (F : Finset (Finset α)), (∀ A ∈ F, A.card = r) →
    b^r < (F.card : ℝ) → ∃ G ⊆ F, G.card = 3 ∧ ∃ K : Finset α,
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

/-- The natural-base version of the sunflower theorem suffices. -/
theorem SunflowerBound.of_nat {C : ℕ}
    (h : ∀ (r : ℕ) (α : Type) (F : Finset (Finset α)), (∀ A ∈ F, A.card = r) →
      C^r < F.card → ∃ G ⊆ F, G.card = 3 ∧ ∃ K : Finset α,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K) : SunflowerBound C :=
  fun r α F hu lt => h r α F hu (by exact_mod_cast lt)

/-- Turn an indexed family into a finite collection using injectivity. -/
theorem SunflowerBound.uniform {b : ℝ} (h : SunflowerBound b) : UniformBound b := by
  intro d r _ ι inst A hf hu
  let f := fun i => (A i).toFinset
  have inj : Function.Injective f := fun _ _ e => hf.1 (Set.toFinset_inj.mp e)
  let F := univ.image f
  have size : ∀ s ∈ F, s.card = r := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    exact (Set.ncard_eq_toFinset_card' _).symm.trans (hu i)
  by_contra! bad
  obtain ⟨G, sub, card, K, hK⟩ := h r _ F size (by
    simpa [F, card_image_of_injective _ inj] using bad)
  obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := two_lt_card_iff.mp (by omega : 2 < G.card)
  obtain ⟨i, _, rfl⟩ := mem_image.mp (sub hx)
  obtain ⟨j, _, rfl⟩ := mem_image.mp (sub hy)
  obtain ⟨k, _, rfl⟩ := mem_image.mp (sub hz)
  apply hf.2 i j k (mt (congrArg f) xy) (mt (congrArg f) yz) (mt (congrArg f) xz.symm)
  have e {i j : ι} (hi : f i ∈ G) (hj : f j ∈ G) (ne : f i ≠ f j) :
      A i ∩ A j = (K : Set (Fin d)) := by
    rw [← hK _ hi _ hj ne]
    simp [f]
  exact ⟨(e hx hy xy).trans (e hy hz yz).symm, (e hy hz yz).trans (e hz hx xz.symm).symm⟩

/-- Apply the indexed-family estimate after coding only the points
in the union of the given sets. -/
theorem UniformBound.sunflower {b : ℝ} (hb : UniformBound b) : SunflowerBound b := by
  intro r α F size large
  by_cases hr : r = 0
  · have h : F.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
      (card_eq_zero.mp ((size x hx).trans hr)).trans (card_eq_zero.mp ((size y hy).trans hr)).symm
    rw [hr, pow_zero] at large
    exact (large.not_ge (by exact_mod_cast h)).elim
  let U := F.biUnion id
  let e := Fintype.equivFin (↥U)
  let f := fun i => (e.symm i).val
  have inj : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  let A (s : Finset α) := f ⁻¹' (s : Set α)
  have sub (x : F) : x.val ⊆ U := subset_biUnion_of_mem id x.property
  have recover {s : Finset α} (hs : s ⊆ U) : f '' A s = (s : Set α) := by
    refine Set.image_preimage_eq_of_subset ?_
    intro a ha
    exact ⟨e ⟨a, hs ha⟩, by simp [f]⟩
  have uniform (x : F) : (A x.val).ncard = r := by
    rw [← (Set.injOn_of_injective inj).ncard_image, recover (sub x),
      Set.ncard_coe_finset, size _ x.property]
  have distinct : Function.Injective (fun x : F => A x.val) := by
    intro x y hxy
    exact Subtype.ext (coe_inj.mp ((recover (sub x)).symm.trans
      ((congrArg (Set.image f) hxy).trans (recover (sub y)))))
  have bad : ¬ SunflowerFree (fun x : F => A x.val) := by
    intro h
    exact large.not_ge (by simpa using hb (Nat.pos_of_ne_zero hr) _ h uniform)
  rw [SunflowerFree, and_iff_right distinct] at bad
  push Not at bad
  obtain ⟨x, y, z, xy, yz, zx, left, right⟩ := bad
  have meet (x y : F) : f '' (A x.val ∩ A y.val) = ↑(x.val ∩ y.val) := by
    rw [← recover (s := x.val ∩ y.val) (inter_subset_left.trans (sub x))]
    simp [A]
  have l : x.val ∩ y.val = y.val ∩ z.val :=
    coe_inj.mp ((meet x y).symm.trans ((congrArg (Set.image f) left).trans (meet y z)))
  have r : y.val ∩ z.val = z.val ∩ x.val :=
    coe_inj.mp ((meet y z).symm.trans ((congrArg (Set.image f) right).trans (meet z x)))
  have xy' : x.val ≠ y.val := fun h => xy (Subtype.ext h)
  have yz' : y.val ≠ z.val := fun h => yz (Subtype.ext h)
  have xz' : x.val ≠ z.val := fun h => zx (Subtype.ext h.symm)
  refine ⟨{x.val, y.val, z.val}, by simp [insert_subset_iff], by simp [xy', yz', xz'],
    x.val ∩ y.val, ?_⟩
  simp only [mem_insert, mem_singleton]
  grind [Finset.inter_comm]

/-- Exactly the same real bases work for ordinary families and for all alphabets. -/
theorem sunflower_iff_capacities {b : ℝ} (hb : 0 ≤ b) :
    SunflowerBound b ↔ ∀ n : ℕ, [NeZero n] → k n ≤ b :=
  ⟨fun h => (uniform_iff hb).mp h.uniform, fun h => UniformBound.sunflower ((uniform_iff hb).mpr h)⟩

/-- With any finite sunflower bound, even a non-optimal one, the real
supremum coincides with the ordinary and joint limits. -/
theorem real_supremum {b : ℝ} (hb : 0 ≤ b) (h : SunflowerBound b) :
    ∃ c : ℝ, c₃ = (c : EReal) ∧ (⨆ n : ℕ, k (n + 1)) = c ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ SunflowerBound t} c ∧
      Tendsto k atTop (nhds c) ∧
      Tendsto (fun nd : ℕ × ℕ => alphaRate nd.1 nd.2) atTop (nhds c) := by
  obtain ⟨c, hc, least, _, hk, _⟩ := real_limits hb h.uniform
  have mono : Monotone (fun n : ℕ => k (n + 1)) :=
    fun _ _ hij => k_mono (Nat.succ_pos _) (Nat.succ_le_succ hij)
  refine ⟨c, hc, (isLUB_of_tendsto_atTop mono (hk.comp (tendsto_add_atTop_nat 1))).ciSup_eq,
    ⟨⟨least.1.1, UniformBound.sunflower least.1.2⟩, ?_⟩, hk, EReal.tendsto_coe.mp ?_⟩
  · rintro t ⟨ht, ht'⟩
    exact least.2 ⟨ht, ht'.uniform⟩
  · exact hc ▸ joint_limit

end Shannon.Complete
