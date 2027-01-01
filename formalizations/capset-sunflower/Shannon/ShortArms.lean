module

public import Shannon.ShortPoints

@[expose] public section

/-!
# A cut on the low arm thins the outside axes

A high row preserves all the outside axes. The low arm first
misses the upper and then cuts the lower. Thus the outside count
undergoes one round of thinning at every rank where we take this arm.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
open scoped Classical BigOperators

variable {E β : Type} [AddCommGroup E] [Module F E] {G : Model β} {L : β → Flag E}
  {s t : Finset β} {d n : ℕ} {o : Option ℕ} {w : β → ℝ} {V : Global cap} {z : ℕ → ℝ}

def Scope (o : Option ℕ) (G : Model β) (L : β → Flag E) (s : Finset β) : Prop :=
  ∀ n, o = some n → Symm G ∧ ∃ (C : Chart E β) (K : Space E), C.Fits G L s K ∧
    C.Count s K n ∧ Chart.Distinct G L s

lemma Scope.all (G : Model β) (L : β → Flag E) (s : Finset β) : Scope none G L s :=
  fun _ e => by contradiction

lemma Scope.sub (h : Scope o G L s) (ht : t ⊆ s) : Scope o G L t := by
  intro n e
  obtain ⟨g, C, K, f, c, v⟩ := h n e
  exact ⟨g, C, K, f.sub ht, c.sub ht, v.sub ht⟩

variable [Finite E] {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → Space E → Prop} {v u : ℝ}

lemma Scope.front (h : Scope o G L s) (f : System d G L s) (a : Form E)
    (ht : t ⊆ s) (ha : ∀ ⦃i⦄, i ∈ t → hit a (L i).1) :
    Scope o G (fun i => Active.cut a (L i)) t := by
  intro n e
  obtain ⟨g, C, K, p, c, v⟩ := h n e
  refine ⟨g, C, K ⊓ a.ker, (p.sub ht).cut a, ?_, v.front f a ht ha⟩
  intro i hi
  rw [p.hit_eq (ht hi) ((ha hi).mono (f.dims (ht hi)).1), c (ht hi)]

def ScopedValue (o : Option ℕ) (V : Global cap) (d : ℕ) (χ : γ → Space E → Prop) (v : ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s : Finset β⦄ ⦃w : β → ℝ⦄,
    System d G L s → Scope o G L s → (∀ i, 0 ≤ w i) → LocalValue V G L s w χ v

def LowValue (o : Option ℕ) (V : Global cap) (d : ℕ) (χ : γ → Space E → Prop) (v : ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s : Finset β⦄ ⦃w : β → ℝ⦄,
    System (d + 1) G L s → Scope o G L s → (∀ i, 0 ≤ w i) →
    ((1 / 2 ^ (d + 1)) / 2) * (1 - 1 / 2 ^ (d + 1)) * v * (∑ i ∈ s, w i) ≤
      𝔼 a, 𝔼 b, 𝔼 c, cost V G w (keep L s (Low a b (χ c)))

omit [Nonempty γ] in
lemma Valued.restrict (h : Valued V d χ v) (o : Option ℕ) : ScopedValue o V d χ v :=
  fun _ _ _ _ _ f _ hw => h f hw

omit [Nonempty γ] in
lemma ScopedValue.univ (h : ScopedValue none V d χ v) : Valued V d χ v :=
  fun _ _ _ _ _ f hw => h f (Scope.all _ _ _) hw

omit [Nonempty γ] in
lemma ScopedValue.weaken (h : ScopedValue o V d χ v) (e : u ≤ v) : ScopedValue o V d χ u := by
  intro β G L s w f p hw
  exact (mul_le_mul_of_nonneg_right e (Finset.sum_nonneg fun _ _ => hw _)).trans (h f p hw)

omit [Nonempty γ] in
lemma ScopedValue.low (h : ScopedValue o V d χ v) : LowValue o V d χ v := by
  intro β G L s w f p hw
  refine low_average_of f fun a b => h (f.after_cut b (subset _ _ _)
    (fun _ hi => (kept.mp hi).2.2)) (p.front f b (subset _ _ _) (fun _ hi => (kept.mp hi).2.2)) hw

lemma ScopedValue.arm (h : ScopedValue (E := E) o V d hit u) (b : LowValue o V d χ v)
    (f : System (d + 1) G L s) (p : Scope o G L s) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ s, w i) * ((1 - 1 / 2 ^ (d + 1)) * (u + (1 / 2 ^ (d + 1)) * v / 2)) ≤
      𝔼 a, 𝔼 b, 𝔼 c, armPrice V G w L s a b (χ c) := by
  simp_rw [armPrice, Finset.expect_add_distrib, Fintype.expect_const]
  refine le_trans (by ring_nf; exact le_rfl)
    (add_le_add (high_average_of f (g := u) (V := V) (w := w) ?_) (b f p hw))
  exact fun a => h (f.after_cut a (subset _ _ _) (fun _ hi => (kept.mp hi).2))
    (p.front f a (subset _ _ _) (fun _ hi => (kept.mp hi).2)) hw

abbrev ScopedBound (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (o : Option ℕ) (V : Global cap) (d : ℕ) (u : ℝ) := ScopedValue (E := E) o V d hit u

lemma ScopedValue.reduce {p : ℝ} (hg : ScopedBound E o V d u) (hp : Marginal d χ p)
    (hv : LowValue o V d χ v) :
    let x : ℝ := 1 / 2 ^ (d + 1)
    let t := (1 - x) * (u + x * v / 2)
    ScopedBound E o V (d + 1) (A V (p * x ^ 2 / 2) t t + (1 - p) * x ^ 2 / 2) := by
  intro x t β G L s w h a hw
  exact reduce_of hp h hw (hg.arm hv h a hw)

abbrev Entry (E : Type) [AddCommGroup E] [Module F E] [Finite E] (o : Option ℕ)
    (V : Global cap) (q : ℝ) := LowValue (E := E) (γ := Unit) o V 0 (fun _ _ => True) q

omit [Nonempty γ] in
/-- Credit a missed row at an arbitrary selector depth. -/
theorem low_thin (h : ∀ i, ScopedValue (E := E) (some i) V d χ (z i)) (n : ℕ) :
    LowValue (E := E) (some n) V d χ (bin n z) := by
  intro β G L s w f p hw
  obtain ⟨g, C, K, hc, c, v⟩ := p n rfl
  let t (a b : Form E) := keep L s (fun X => ¬hit a X.2 ∧ hit b X.1)
  let W (a : Form E) (i : β) := z (C.countAfter K a i) * w i
  have avg (a : Form E) :
      (𝔼 b, ∑ i ∈ t a b, W a i) = (1 - 1 / 2 ^ (d + 1)) * (∑ i ∈ keep L s (missed a), W a i) := by
    have eq (b : Form E) : t a b = keep L (keep L s (missed a)) (front b) := by
      ext i; simp only [t, kept, front, missed, and_assoc]
    simp_rw [eq]
    apply mass_mean (W a) L _ front
    intro i hi
    exact prob_hit (f.dims (kept.mp hi).1).2.1
  have av : (𝔼 a, ∑ i ∈ keep L s (missed a), W a i) =
      1 / 2 ^ (d + 1 + 1) * bin n z * (∑ i ∈ s, w i) := by
    simp only [keep, Finset.sum_filter]
    rw [Finset.expect_sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have e := hc.thin hi z
    rw [c hi, prob_miss (f.dims hi).2.2] at e
    rw [← e, Finset.expect_mul]
    exact mean_eq fun a => by by_cases p : hit a (L i).2 <;> simp [missed,
      ind, p, Chart.countAfter, W]
  refine le_trans (b := 𝔼 a, 𝔼 b, ∑ i ∈ t a b, W a i) ?_ ?_
  · simp_rw [avg, ← Finset.mul_expect, av, pow_succ _ (d + 1)]
    exact le_of_eq (by ring)
  refine mean_le fun a => mean_le fun b => ?_
  have sub : t a b ⊆ s := subset _ _ _
  have hit' : ∀ ⦃i⦄, i ∈ t a b → hit b (L i).1 := fun _ hi => (kept.mp hi).2.2
  have u := (hc.sub sub).miss (a := a) (fun _ hi => (kept.mp hi).2.1)
  have eq (i) (hi : i ∈ t a b) : C.outside (K ⊓ a.ker ⊓ b.ker) i =
      C.outside (K ⊓ a.ker) i := u.hit_eq hi ((hit' hi).mono (f.dims (sub hi)).1)
  have fs := f.after_cut b sub hit'
  have vs := v.front f b sub hit'
  have uc := u.cut b
  have q : ∀ r ⊆ t a b, ∀ k, C.Count r (K ⊓ a.ker ⊓ b.ker) k →
      LocalValue V G (fun i => Active.cut b (L i)) r w χ (z k) := by
    intro r hr k ck
    refine h k (fs.sub hr) ?_ hw
    rintro _ h'
    cases h'
    exact ⟨g, C, _, uc.sub hr, ck, vs.sub hr⟩
  refine le_trans ?_ ((uc.aggregate vs g hw q).trans ?_)
  · exact le_of_eq (Finset.sum_congr rfl fun i hi => by rw [eq i hi]; rfl)
  refine mean_le fun r => cost_mono V G w ?_
  intro i hi
  obtain ⟨hi, hr⟩ := kept.mp hi
  exact kept.mpr ⟨(kept.mp hi).1, (kept.mp hi).2.1, (kept.mp hi).2.2, hr⟩

end Shannon.Layer.Active
