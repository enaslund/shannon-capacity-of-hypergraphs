module

public import F7.Ordered

/-!
# Pricing sets of variable-length words

A site has a relation and an integer length. A sample is any finite
family of points, with weight δ^length. We extend the finite valuation
by taking the supremum over samples. For products, projection to both
factors gives the upper bound and taking all pairs gives the reverse
bound. This construction will let us compare several suffixes at once.
-/

@[expose] public section
noncomputable section
namespace Shannon.Seven
open Tensor
open scoped NNReal

abbrev F := ZMod 7

/-- A rational strictly below the reciprocal of the stated floor. -/
def scale : ℕ := 10 ^ 40
def numerator : ℕ := 2244518890688953270346997924597612580380
def δ : ℝ := numerator / (scale : ℝ)

lemma δ_pos : 0 < δ := by norm_num [δ, numerator, scale]

def target : Graph := ⟨⟨F, P73, fun _ => rfl, fun _ => 1⟩, 0, one_pos⟩

/-- A hypothetical valuation under the proposed upper bound. -/
structure Market where
  V : Global target
  small : δ * V.val target < 1

class Site (α : Type) where
  ap : Weak α
  refl : ∀ x, ap x x x
  len : α → ℕ

export Site (ap len)

variable {α β ι κ : Type} [Site α] [Site β]

instance : Site (α × β) where
  ap x y z := ap x.1 y.1 z.1 ∧ ap x.2 y.2 z.2
  refl _ := ⟨Site.refl _, Site.refl _⟩
  len x := len x.1 + len x.2

def sample [Fintype ι] [Nonempty ι] (f : ι → α) : Graph :=
  ⟨⟨ι, fun i j k => ap (f i) (f j) (f k), fun _ => Site.refl _,
    fun i => δ.toNNReal ^ len (f i)⟩,
   Classical.arbitrary ι, pow_pos (Real.toNNReal_pos.mpr δ_pos) _⟩

def tensor (a b : Graph) : Graph :=
  ⟨a.val.prod b.val, by
    obtain ⟨i, hi⟩ := a.property
    obtain ⟨j, hj⟩ := b.property
    exact ⟨(i, j), mul_pos hi hj⟩⟩

def unit (d : ℕ) : Graph := ⟨Weighted.atom (δ.toNNReal ^ d), (),
  pow_pos (Real.toNNReal_pos.mpr δ_pos) d⟩

namespace Market

variable (M : Market)

theorem unit_value (d : ℕ) : M.V.val (unit d) = δ ^ d := by
  apply le_antisymm
  · refine (M.V.bounds _).2.trans ?_
    change (∑ _ : Unit, ((δ.toNNReal ^ d : ℝ≥0) : ℝ)) ≤ _
    simp [max_eq_left δ_pos.le]
  · simpa [unit, Weighted.atom, max_eq_left δ_pos.le] using M.V.singleton (unit d) ()

theorem tensor_value (a b : Graph) :
    M.V.val (tensor a b) = M.V.val a * M.V.val b := M.V.multiply a b _ rfl

/-- We will bound the prices of all samples by one common geometric series. -/
class Limited (M : Market) (α : Type) [Site α] : Prop where
  bound : ∃ r : ℝ, 0 ≤ r ∧ ∀ {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → α),
    M.V.val (sample f) ≤ r

def bids (s : Set α) : Set ℝ :=
  {r | r = 0 ∨ ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (f : ι → α),
    (∀ i, f i ∈ s) ∧ r = M.V.val (sample f)}

def price (s : Set α) : ℝ := sSup (M.bids s)

theorem bounded [Limited M α] (s : Set α) : BddAbove (M.bids s) := by
  obtain ⟨r, hr, h⟩ := Limited.bound (M := M) (α := α)
  refine ⟨r, ?_⟩
  rintro _ (rfl | ⟨ι, fi, ne, f, _, rfl⟩)
  · exact hr
  · exact h f

theorem nonneg [Limited M α] (s : Set α) : 0 ≤ M.price s :=
  le_csSup (M.bounded s) (.inl rfl)

theorem upper {s : Set α} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → α),
       (∀ i, f i ∈ s) → M.V.val (sample f) ≤ r) : M.price s ≤ r := by
  apply csSup_le ⟨0, .inl rfl⟩
  rintro _ (rfl | ⟨ι, fi, ne, f, hf, rfl⟩)
  · exact hr
  · exact h f hf

theorem lower [Limited M α] {s : Set α} [Fintype ι] [Nonempty ι]
    (f : ι → α) (hf : ∀ i, f i ∈ s) : M.V.val (sample f) ≤ M.price s :=
  le_csSup (M.bounded s) (.inr ⟨ι, inferInstance, inferInstance, f, hf, rfl⟩)

theorem mono [Limited M α] {s t : Set α} (h : s ⊆ t) : M.price s ≤ M.price t :=
  M.upper (M.nonneg _) fun f hf => M.lower f (fun i => h (hf i))

theorem singleton [Limited M α] (x : α) : M.price {x} = δ ^ len x := by
  apply le_antisymm
  · refine M.upper (pow_pos δ_pos _).le ?_
    intro ι fi ne f hf
    rw [← M.unit_value]
    exact M.V.transport _ _ ⟨fun _ => (), fun i j k _ => by
      change ι at i j k
      change ap (f i) (f j) (f k)
      simp only [show ∀ i, f i = x from hf]
      exact Site.refl _, fun i => by
        change ι at i
        change δ.toNNReal ^ len x = δ.toNNReal ^ len (f i)
        rw [show f i = x from hf i]⟩
  · refine le_trans ?_ (M.lower (fun _ : Unit => x) fun _ => rfl)
    simpa [sample, max_eq_left δ_pos.le] using M.V.singleton (sample (fun _ : Unit => x)) ()

theorem pos [Limited M α] {s : Set α} (h : s.Nonempty) : 0 < M.price s := by
  obtain ⟨x, hx⟩ := h
  exact (pow_pos δ_pos _).trans_le ((M.singleton x).symm.le.trans
    (M.mono (Set.singleton_subset_iff.mpr hx)))

theorem prod_bound [Fintype ι] [Nonempty ι] (f : ι → α × β) :
    M.V.val (sample f) ≤
    M.V.val (sample (fun i => (f i).1)) * M.V.val (sample (fun i => (f i).2)) := by
  rw [← M.tensor_value]
  refine M.V.transport _ _ ⟨fun i => (i, i), fun _ _ _ h => h, ?_⟩
  intro i
  exact (pow_add δ.toNNReal (len (f i).1) (len (f i).2)).symm

instance [Limited M α] [Limited M β] : Limited M (α × β) where
  bound := by
    obtain ⟨a, ha, h⟩ := Limited.bound (M := M) (α := α)
    obtain ⟨b, hb, k⟩ := Limited.bound (M := M) (α := β)
    exact ⟨a*b, mul_nonneg ha hb, fun f => (M.prod_bound f).trans
      (mul_le_mul (h _) (k _) (M.V.pos _).le ha)⟩

theorem mul_upper [Limited M α] {s : Set α} {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (h : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → α),
       (∀ i, f i ∈ s) → M.V.val (sample f) * r ≤ t) :
    M.price s * r ≤ t := by
  rcases hr.eq_or_lt with hr | hr
  · rwa [← hr, mul_zero]
  rw [← le_div_iff₀ hr]
  exact M.upper (div_nonneg ht hr.le) fun f hf => (le_div_iff₀ hr).mpr (h f hf)

theorem product [Limited M α] [Limited M β] (s : Set α) (t : Set β) :
    M.price (s ×ˢ t) = M.price s * M.price t := by
  apply le_antisymm
  · refine M.upper (mul_nonneg (M.nonneg _) (M.nonneg _)) ?_
    intro ι fi ne f hf
    exact (M.prod_bound f).trans (mul_le_mul (M.lower _ fun i => (hf i).1)
      (M.lower _ fun i => (hf i).2) (M.V.pos _).le (M.nonneg _))
  · refine M.mul_upper (M.nonneg _) (M.nonneg _) ?_
    intro ι fi ne f hf
    rw [mul_comm]
    refine M.mul_upper (M.V.pos _).le (M.nonneg _) ?_
    intro κ fk nk g hg
    rw [← M.tensor_value]
    refine le_trans ?_ (M.lower (fun p : κ × ι => (f p.2, g p.1))
      (fun p => ⟨hf p.2, hg p.1⟩))
    refine M.V.transport _ _ ⟨id, fun _ _ _ h => And.symm h, ?_⟩
    intro i
    exact (pow_add δ.toNNReal (len (f i.2)) (len (g i.1))).trans (mul_comm _ _)

theorem map [Limited M α] [Limited M β] {s : Set α} {t : Set β}
    (f : α → β) (d : ℕ) (into : ∀ x ∈ s, f x ∈ t)
    (back : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ap (f x) (f y) (f z) → ap x y z)
    (weight : ∀ x ∈ s, len (f x) = len x + d) :
    M.price s * δ ^ d ≤ M.price t := by
  refine M.mul_upper (pow_pos δ_pos d).le (M.nonneg _) ?_
  intro ι fi ne u hu
  rw [← M.unit_value, ← M.tensor_value]
  refine le_trans ?_ (M.lower (f ∘ u) (fun i => into _ (hu i)))
  refine M.V.transport _ _ ⟨Prod.fst, fun i j k h =>
    ⟨back _ (hu i.1) _ (hu j.1) _ (hu k.1) h, trivial⟩, ?_⟩
  intro i
  change ι × Unit at i
  change δ.toNNReal ^ len (f (u i.1)) = δ.toNNReal ^ len (u i.1) * δ.toNNReal ^ d
  rw [weight _ (hu _), pow_add]

theorem pair [Limited M α] {s t u : Set α} (hs : s ⊆ u) (ht : t ⊆ u)
    (l : ∀ x ∈ t, ∀ y ∈ s, ∀ z ∈ s, ¬ ap x y z)
    (r : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ t, ¬ ap x y z)
    (b : ∀ x ∈ t, ∀ y ∈ s, ∀ z ∈ t, ¬ ap x y z) :
    M.price s + M.price t ≤ M.price u := by
  rw [← le_sub_iff_add_le]
  refine M.upper (sub_nonneg.mpr (M.mono ht)) ?_
  intro ι fi ni f hf
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  refine M.upper (sub_nonneg.mpr (M.lower f (fun i => hs (hf i)))) ?_
  intro κ fk nk g hg
  rw [le_sub_iff_add_le']
  have inc : ∀ i, Sum.elim f g i ∈ u := by
    rintro (i | i)
    · exact hs (hf i)
    · exact ht (hg i)
  refine le_trans ?_ (M.lower _ inc)
  exact ordered_sum _ _ _ _ Sum.inl Sum.inr
    (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ => rfl) (fun _ => rfl)
    (fun i j k => l _ (hg i) _ (hf j) _ (hf k))
    (fun i j k => r _ (hf i) _ (hf j) _ (hg k))
    (fun i j k => b _ (hg i) _ (hf j) _ (hg k))

/-- An ordered family of blocks can be priced independently. Ranks may tie
provided the midpoint test still forces agreement of the three choices. -/
theorem ordered [Limited M α] {s : Set α} {l : List ι} {w : ι → ℝ} (rank : ι → ℕ)
    (B : ι → Set α) (nd : l.Nodup) (inc : ∀ i ∈ l, B i ⊆ s)
    (low : ∀ i ∈ l, w i ≤ M.price (B i))
    (test : ∀ i ∈ l, ∀ j ∈ l, ∀ k ∈ l, rank j ≤ rank i → rank j ≤ rank k →
      ∀ x ∈ B i, ∀ y ∈ B j, ∀ z ∈ B k, ap x y z → i = j ∧ j = k) :
    (l.map w).sum ≤ M.price s := by
  classical
  let U (d : Finset ι) : Set α := {x | ∃ i ∈ d, x ∈ B i}
  have bound (d : Finset ι) (hd : ∀ i ∈ d, i ∈ l) : ∑ i ∈ d, w i ≤ M.price (U d) := by
    induction d using Finset.strongInductionOn with
    | _ d ih =>
      rcases d.eq_empty_or_nonempty with rfl | hn
      · simpa using M.nonneg (U ∅)
      obtain ⟨j, hj, hmin⟩ := d.exists_min_image rank hn
      have hi := Finset.erase_subset j d
      have step := ih (d.erase j) (Finset.erase_ssubset hj) (fun i h => hd i (hi h))
      rw [← Finset.add_sum_erase d w hj]
      apply (add_le_add (low j (hd j hj)) step).trans
      have eq (i : ι) (h : i ∈ d) (k : ι) (g : k ∈ d) :=
        test i (hd i h) j (hd j hj) k (hd k g) (hmin i h) (hmin k g)
      apply M.pair (s := B j) (t := U (d.erase j)) (u := U d) (fun _ h => ⟨j, hj, h⟩)
        (by rintro x ⟨i, h, hx⟩; exact ⟨i, hi h, hx⟩)
      · rintro x ⟨i, h, hx⟩ y hy z hz e
        exact (Finset.mem_erase.mp h).1 (eq i (hi h) j hj x hx y hy z hz e).1
      · rintro x hx y hy z ⟨i, h, hz⟩ e
        exact (Finset.mem_erase.mp h).1 (eq j hj i (hi h) x hx y hy z hz e).2.symm
      · rintro x ⟨i, h, hx⟩ y hy z ⟨k, g, hz⟩ e
        exact (Finset.mem_erase.mp h).1 (eq i (hi h) k (hi g) x hx y hy z hz e).1
  rw [← List.sum_toFinset w nd]
  refine (bound _ (fun _ h => List.mem_toFinset.mp h)).trans (M.mono ?_)
  rintro x ⟨i, hi, hx⟩
  exact inc i (List.mem_toFinset.mp hi) hx

end Market
end Shannon.Seven
