module

public import Shannon.ReturnSplit

@[expose] public section

/-!
# The contribution of returns at positive rank

Choose the same test on the two classes of ordinary flags. This
lets us add their contributions. The induction in `Bound.reduce`
tracks the extra contribution from returning flags through a
decrease of rank.
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {β : Type} {G : Model β}
  {L : β → Flag E} {s m t : Finset β} {w : β → ℝ} {V : Global cap} {d n : ℕ} {g : ℝ}

variable {x : β → Prop} {f : β → E}

def prices (V : Global cap) (G : Model β) (w : β → ℝ) (L : β → Flag E)
    (s m t : Finset β) (r a b : Form E) (χ : Space E → Prop) : Fin 3 → ℝ :=
  ![(∑ i ∈ keep L s (center a b χ id), w i) + (∑ i ∈ keep L m (Ray a b), w i),
    rise V G w L s m t r a b χ, rise V G w L s m t r b a χ]

def total (L : β → Flag E) (s m t : Finset β) (a : Form E) :=
  selected L s m a ∪ keep L t (front a)

def used (r a b : Form E) (X : Flag E) := ∃ i, ticket r a b i X

section
variable (V : Global cap) (r a b : Form E) (χ : Space E → Prop)

omit [Finite E] in
lemma prices_nonneg (G : Model β) (L : β → Flag E) (s m t : Finset β) (hw : ∀ i, 0 ≤ w i)
    (i : Fin 3) : 0 ≤ prices V G w L s m t r a b χ i := by
  fin_cases i
  · exact add_nonneg (Finset.sum_nonneg fun i _ => hw i) (Finset.sum_nonneg fun i _ => hw i)
  all_goals exact add_nonneg (cost_nonneg _ _ _ _) (cost_nonneg _ _ _ _)

lemma Pack.signed (h : Pack d G L s m t x f r) (hw : ∀ i, 0 ≤ w i) :
    Target.signed.price V (prices V G w L s m t r a b χ) ≤
      cost V G w (keep L s (claimed a b χ) ∪ keep L m (inGate a b) ∪ keep L t (used r a b)) := by
  apply quotient V G w Target.signed _ (box L s m t r a b χ) _ hw
  · intro i j hj
    simp only [box, placed, Finset.mem_union, kept] at hj ⊢
    rcases hj with ((⟨p, q⟩ | ⟨p, q⟩) | ⟨p, q⟩)
    · exact .inl (.inl ⟨p, i, q⟩)
    · exact .inl (.inr ⟨p, i, q⟩)
    · exact .inr ⟨p, i, q⟩
  · exact fun _ _ _ _ _ _ => h.project
  · intro i
    fin_cases i
    · exact (h.base.centerPrice V a b χ hw h.symm).trans (cost_mono V G w Finset.subset_union_left)
    · refine (h.arm r a b χ V hw).trans (cost_mono _ _ _
        (Finset.union_subset_union (Finset.Subset.refl _) ?_))
      exact fun _ hi => kept.mpr ⟨(kept.mp hi).1, .inl ⟨rfl, (kept.mp hi).2⟩⟩
    · refine (h.arm r b a χ V hw).trans (cost_mono _ _ _
        (Finset.union_subset_union ?_ ?_))
      · exact Finset.union_subset_union
          (fun _ hi => kept.mpr ⟨(kept.mp hi).1, (kept.mp hi).2.1, by simp⟩) (Finset.Subset.refl _)
      exact fun _ hi => kept.mpr ⟨(kept.mp hi).1, .inr ⟨rfl, (kept.mp hi).2⟩⟩

lemma Pack.value (h : Pack d G L s m t x f r) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ keep L s (center a b χ Not), w i) +
      Target.signed.price V (prices V G w L s m t r a b χ) ≤
        cost V G w (total L s m t (a + b)) := by
  refine (add_le_add (centerValue V a b χ Not h.base.flags hw) (h.signed V r a b χ hw)).trans ?_
  refine (h.split V hw (subset _ _ _) (subset _ _ _) (subset _ _ _)
    (subset _ _ _) (h.base.flags.center_separated a b χ) ?_ ?_).trans
    (cost_mono _ _ _ ?_)
  · intro i j hi hj eq
    obtain ⟨_, _, g⟩ := kept.mp hj
    exact g.noCore eq.symm (kept.mp hi).2.1
  · intro i j k hi l
    obtain ⟨hi, v, q⟩ := kept.mp hi
    have dim := h.dim hi
    have d (j) (sj : j ∈ s) := h.base.flags.dims sj
    have co {j} (p : j ∈ keep L s (center a b χ Not)) : Core a b (L j) := (kept.mp p).2.1
    cases l with
    | xx sj sk _ _ lo up =>
      have inc : (L k).1 ≤ (L i).1 := (d k sk).1.trans up.le
      exact ⟨fun p _ => q.seen (d j sj) (lo.le.trans inc) dim (co p),
        fun p _ => q.seen (d k sk) inc dim (co p)⟩
    | tz tj sk _ _ eq =>
      exact ⟨fun p _ => Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ (kept.mp p).1) tj,
        fun p _ => q.last eq (co p)⟩
    | tm tj sk =>
      exact ⟨fun p _ => Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ (kept.mp p).1) tj,
        fun p _ => sk (kept.mp p).1⟩
    | xz sj sk _ _ side =>
      refine ⟨fun p _ => q.seen (d j sj) side.sub dim (co p), ?_⟩
      intro p z
      rcases z with z | z | z
      · exact q.seen (d j sj) side.sub dim (co z)
      · obtain ⟨_, w, z, _⟩ := kept.mp z
        exact (kept.mp p).2.2 (side.force (d j sj) dim q (co p) z).2
      · exact Finset.disjoint_left.mp h.dis (Finset.mem_union_left _ sj) (kept.mp z).1
  · intro i hi
    simp only [total, selected, Finset.mem_union, kept] at hi ⊢
    rcases hi with ⟨p, q⟩ | ((⟨p, _, e, _⟩ | ⟨p, _, e⟩) | ⟨p, _, e⟩)
    · exact .inl (.inl ⟨p, q.1.2.2⟩)
    · exact .inl (.inl ⟨p, e.active (h.base.flags.dims p).1⟩)
    · exact .inl (.inr ⟨p, e.active⟩)
    · refine .inr ⟨p, ?_⟩
      rcases e with ⟨_, e⟩ | ⟨_, e⟩
      · exact e.active
      · rw [add_comm]; exact e.active

end

/-! ## Counting the surviving returns in a positive arm -/

variable {r : Form E} {v p l : ℝ} {γ : Type} [Fintype γ] [Nonempty γ] {χ : γ → Space E → Prop}

def Bound (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (n : ℕ) (V : Global cap) (d : ℕ) (g l : ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s m t : Finset β⦄
    ⦃x : β → Prop⦄ ⦃f : β → E⦄ ⦃r : Form E⦄ ⦃w : β → ℝ⦄,
    Pack d G L s m t x f r → Charts n G L s x → (∀ i, 0 ≤ w i) →
    g * (∑ i ∈ s, w i) + markRate V d * (1 - 1 / 2 ^ d) * (∑ i ∈ m, w i) + l * (∑ i ∈ t, w i) ≤
      𝔼 a, cost V G w (total L s m t a)

omit [Nonempty γ] in
lemma Pack.low (h : Pack (d + 1) G L s m t x f r) (p : Charts n G L s x)
    (hw : ∀ i, 0 ≤ w i) (hv : LowValue (some n) V d χ v) :
    ((1 / 2 ^ (d + 1)) / 2) * (1 - 1 / 2 ^ (d + 1)) * v * (∑ i ∈ s, w i) ≤
      𝔼 a, 𝔼 b, 𝔼 c, cost V G w (keep L s (Low a b (χ c))) := by
  have h₁ := hv (h.base.flags.sub (Finset.filter_subset _ _)) p.1 hw
  have h₂ := hv (h.base.flags.sub (Finset.filter_subset _ _)) p.2 hw
  have z := add_le_add h₁ h₂
  rw [← mul_add, Finset.sum_filter_add_sum_filter_not] at z
  refine z.trans ?_
  simp_rw [← Finset.expect_add_distrib]
  refine mean_le fun a => mean_le fun b => mean_le fun c => sum_cost V hw
    (fun _ hi => kept.mpr ⟨(Finset.mem_filter.mp (kept.mp hi).1).1, (kept.mp hi).2⟩)
    (fun _ hi => kept.mpr ⟨(Finset.mem_filter.mp (kept.mp hi).1).1, (kept.mp hi).2⟩) h.symm ?_ ?_
  · intro i j k hi hj hk e
    obtain ⟨hi, _⟩ := Finset.mem_filter.mp (kept.mp hi).1
    obtain ⟨hj, rj⟩ := Finset.mem_filter.mp (kept.mp hj).1
    obtain ⟨hk, rk⟩ := Finset.mem_filter.mp (kept.mp hk).1
    exact rk (h.kinds hj hk hi (h.symm.rot e) rj)
  · intro i j k hi hj hk e
    obtain ⟨hi, ri⟩ := Finset.mem_filter.mp (kept.mp hi).1
    obtain ⟨hj, _⟩ := Finset.mem_filter.mp (kept.mp hj).1
    obtain ⟨hk, rk⟩ := Finset.mem_filter.mp (kept.mp hk).1
    exact ri (h.kinds hk hi hj (h.symm.rot (h.symm.rot e)) rk)

lemma Pack.high (h : Pack (d + 1) G L s m t x f r) (p : Charts n G L s x)
    (hw : ∀ i, 0 ≤ w i) (hg : Bound E n V d g l) :
    let y : ℝ := 1 / 2 ^ (d + 1)
    (1 - y) * g * (∑ i ∈ s, w i) + (1 - y) * (1 - 2 * y) * markRate V d * (∑ i ∈ m, w i) +
      (1 - y) * l * (∑ i ∈ t, w i) ≤
      𝔼 a, 𝔼 b, cost V G w (highPiece L s m a b ∪ keep L t (run r a b)) := by
  intro y
  have ma : 𝔼 a, ∑ i ∈ keep L s (front a), w i = (1 - y) * (∑ i ∈ s, w i) :=
    mass_mean w L s front fun _ hi => prob_hit (h.base.flags.dims hi).2.1
  have mb : 𝔼 a, ∑ i ∈ keep L m (front a), w i = (1 - y) * (∑ i ∈ m, w i) :=
    mass_mean w L m front fun _ hi => prob_hit (h.base.dim hi)
  have mc : 𝔼 a, ∑ i ∈ keep L t (advance r a), w i = (1 - y) * (∑ i ∈ t, w i) :=
    mass_mean w L t (advance r) fun _ hi => prob_hit (rank_cut (h.live hi) (h.dim hi))
  rw [show 2 * y = 1 / 2 ^ d by unfold y; rw [pow_succ]; ring]
  refine le_trans (b := g * (𝔼 a, ∑ i ∈ keep L s (front a), w i) +
      markRate V d * (1 - 1 / 2 ^ d) * (𝔼 a, ∑ i ∈ keep L m (front a), w i) +
      l * (𝔼 a, ∑ i ∈ keep L t (advance r a), w i))
    (by rw [ma, mb, mc]; exact le_of_eq (by ring)) ?_
  simp_rw [Finset.mul_expect, ← Finset.expect_add_distrib]
  apply mean_le
  intro a
  obtain ⟨z, k⟩ := h.cut a
  refine (hg k (p.cut h.base.flags a) hw).trans (mean_le fun b => cost_mono _ _ _ ?_)
  intro i hi
  simp only [total, selected, highPiece, Finset.mem_union, kept] at hi ⊢
  rcases hi with ((⟨⟨hi, ha⟩, hb⟩ | ⟨⟨hi, ha⟩, hb⟩) | ⟨⟨hi, ha⟩, hb⟩)
  · exact .inl (.inl ⟨hi, ha, hb⟩)
  · exact .inl (.inr ⟨hi, ha, hb⟩)
  · exact .inr ⟨hi, ha, hb⟩

lemma Pack.rise_mean (h : Pack (d + 1) G L s m t x f r) (p : Charts n G L s x)
    (hw : ∀ i, 0 ≤ w i) (hg : Bound E n V d g l) (hv : LowValue (some n) V d χ v) :
    let y : ℝ := 1 / 2 ^ (d + 1)
    (∑ i ∈ s, w i) * ((1 - y) * (g + y * v / 2)) + (∑ i ∈ m, w i) *
      ((1 - y) * (1 - 2 * y) * markRate V d) +
      (1 - y) * l * (∑ i ∈ t, w i) ≤
      𝔼 a, 𝔼 b, 𝔼 c, rise V G w L s m t r a b (χ c) := by
  intro y
  simp_rw [rise, Finset.expect_add_distrib, Fintype.expect_const]
  exact le_trans (by unfold y; ring_nf; exact le_rfl)
    (add_le_add (h.high p hw hg) (h.low p hw hv))

/-! ## The common center price and a bonus in both arms -/

private lemma improved (V : Global cap) {x t e : ℝ}
    (ex : x = 1 / 2 ^ (d + 1)) (h₀ : d = 0 → t ≤ 3 * (p * x ^ 2 / 2))
    (hx : 0 < x) (hx' : x ≤ 1 / 2) (hp : 0 < p) (hp' : p ≤ 1) (ht : x / 4 ≤ t)
    {a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (he : p * x ^ 2 / 2 ≤ e * t) :
    let j := a * (p * x ^ 2 / 2) + b * (2 * x * (1 - x))
    let k := a * t + b * ((1 - x) * (1 - 2 * x) * markRate V d) + z
    a * A V (p * x ^ 2 / 2) t t + b * ((1 - x) * markRate V (d + 1)) +
      (1 - e * (1 - rate V)) * z ≤ A V j k k := by
  intro j k
  let u := p * x ^ 2 / 2
  have hu : 0 < u := by unfold u; positivity
  have hr := (mark_bounds V d).1
  have hx₁ : 0 < 1 - x := by linarith
  have hx₂ : 0 ≤ 1 - 2 * x := by linarith
  have ht' : 0 < t := by linarith
  have hj : 0 ≤ j := by unfold j; positivity
  have hk : 0 ≤ k := by unfold k; positivity
  let w := z / t
  have hw : 0 ≤ w := by unfold w; positivity
  have e₀ : w * t = z := div_mul_cancel₀ _ ht'.ne'
  have l := ray_profit V ex h₀ hx hx' hp hp' ht (add_nonneg ha hw) hb
  have h₁ : A V 1 0 0 ≤ 1 := by
    have h := signed.upper V (w := ![1, 0, 0]) (by intro i; fin_cases i <;> norm_num)
    simpa [A, Fin.sum_univ_succ] using h
  have h₂ : (a + w) * A V u t t + b * ((1 - x) * markRate V (d + 1)) ≤
    1 * A V j k k + (w * u) * A V 1 0 0 := by
    refine l.trans ?_
    rw [A, A, A]
    refine signed.mix V (by intro i; fin_cases i <;> simp [hj, hk])
      (by intro i; fin_cases i <;> norm_num) zero_le_one (mul_nonneg hw hu.le) ?_
    intro i
    fin_cases i <;> simp <;> (first | unfold j u | unfold k) <;> linarith only [e₀]
  change u ≤ e * t at he
  have z₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hw)
    (sub_nonneg.mpr (rate_le V))
  rw [mul_left_comm w e, e₀] at z₁
  change a * A V u t t + _ + _ ≤ _
  linarith only [h₂, e₀, z₁, mul_le_mul_of_nonneg_left (rate_line V hu ht') hw,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg hw hu.le)]

theorem Bound.reduce (hg : Bound E n V d g l) (hl : 0 ≤ l) {e : ℝ}
    (he : p * (1 / 2 ^ (d + 1)) ^ 2 / 2 ≤ e * ((1 - 1 / 2 ^ (d + 1)) *
      (g + (1 / 2 ^ (d + 1)) * v / 2))) (hp : Marginal d χ p)
    (hv : LowValue (some n) V d χ v) (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (ht : (1 / 2 ^ (d + 1)) / 4 ≤ (1 - 1 / 2 ^ (d + 1)) * (g + (1 / 2 ^ (d + 1)) * v / 2))
    (h₀ : d = 0 → g + v / 4 ≤ 3 * p / 4) :
    let x : ℝ := 1 / 2 ^ (d + 1)
    let t := (1 - x) * (g + x * v / 2)
    Bound E n V (d + 1) (A V (p * x ^ 2 / 2) t t + (1 - p) * x ^ 2 / 2) ((1 - e * (1 - rate V)) *
      ((1 - x) * l)) := by
  intro x t β G L s m u X f r w h chart hw
  let n := ∑ i ∈ s, w i
  let Lm := ∑ i ∈ m, w i
  let j := n * (p * x ^ 2 / 2) + Lm * (2 * x * (1 - x))
  let extra := (1 - x) * l * (∑ i ∈ u, w i)
  let k := n * t + Lm * ((1 - x) * (1 - 2 * x) * markRate V d) + extra
  let W (a b : Form E) (c : γ) := prices V G w L s m u r a b (χ c)
  let Q (a b : Form E) (c : γ) := ∑ i ∈ keep L s (center a b (χ c) Not), w i
  have hn : 0 ≤ n := Finset.sum_nonneg fun i _ => hw i
  have hlm : 0 ≤ Lm := Finset.sum_nonneg fun i _ => hw i
  have hw' (i : Fin 3) : ![j, k, k] i ≤ 𝔼 a, 𝔼 b, 𝔼 c, W a b c i := by
    fin_cases i
    · change j ≤ 𝔼 a, 𝔼 b, 𝔼 c, ((∑ i ∈ keep L s (center a b (χ c) id), w i) +
          (∑ i ∈ keep L m (Ray a b), w i))
      simp_rw [Finset.expect_add_distrib]
      rw [center_average h.base.flags w id (χ := χ) hp, h.base.ray_average w]
      unfold j x n Lm
      exact le_of_eq (by ring)
    · exact h.rise_mean chart hw hg hv
    · rw [Finset.expect_comm]
      exact h.rise_mean chart hw hg hv
  have signedMean := three_means V signed W (fun a b c =>
    prices_nonneg V r _ _ _ G L s m u hw) hw'
  have hq : (1 - p) * x ^ 2 / 2 * n = 𝔼 a, 𝔼 b, 𝔼 c, Q a b c := by
    refine (center_average h.base.flags w Not (χ := χ) ?_).symm
    intro T hT
    simp_rw [ind_not, Finset.expect_sub_distrib, Fintype.expect_const, hp T hT]
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1 / 2 := by
    unfold x
    gcongr
    exact le_self_pow₀ (by norm_num) (by omega)
  have hd : 0 ≤ extra := mul_nonneg (mul_nonneg (by linarith) hl)
    (Finset.sum_nonneg fun _ _ => hw _)
  have cut : d = 0 → t ≤ 3 * (p * x ^ 2 / 2) := by
    intro hd
    simp only [t, x, hd]
    norm_num
    linarith only [h₀ hd]
  have profit := improved V rfl cut hx hx' hp₀ hp₁ ht hn hlm hd he
  refine le_trans (b := (1 - p) * x ^ 2 / 2 * n + A V j k k) ?_ ?_
  · change _ * n + markRate V (d + 1) * (1 - x) * Lm + (1 - e * (1 - rate V)) *
      ((1 - x) * l) * (∑ i ∈ u, w i) ≤ _
    change _ ≤ A V j k k at profit
    unfold extra at profit
    linarith only [profit]
  refine (add_le_add hq.le signedMean).trans ?_
  simp_rw [← Finset.expect_add_distrib]
  let C (a : Form E) := cost V G w (total L s m u a)
  have eq (a : Form E) : (𝔼 b, C (a + b)) = 𝔼 θ, C θ :=
    Fintype.expect_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
  have eq' : (𝔼 a, 𝔼 b, 𝔼 _c : γ, C (a + b)) = 𝔼 θ, C θ := by
    simp_rw [Fintype.expect_const, eq, Fintype.expect_const]
  refine le_trans ?_ eq'.le
  exact mean_le fun a => mean_le fun b => mean_le fun c => h.value V r a b (χ c) hw

end Shannon.Layer.Active.Return
