module

public import Shannon.ActiveGates
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section

/-!
# The expected value of a prescribed split

Work inside the original vertex set throughout. For the two signed arms
we can add the two contributions because an edge cannot go from a low
flag to a high flag in its cyclic order. A center failing the selector
can be charged separately, since no proper edge can touch it.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
variable {T : Graph}
open scoped Classical

variable {E β : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]

structure System (d : ℕ) (G : Model β) (L : β → Flag E) (s : Finset β) : Prop where
  dims : ∀ ⦃i⦄, i ∈ s → Dims d (L i)
  edges : ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s → G.H i j k →
    (i = j ∧ j = k) ∨ Edge (L i) (L j) (L k) ∨ Edge (L i) (L k) (L j)

variable {V : Global T} {G : Model β} {L : β → Flag E} {s t u : Finset β}
    {d : ℕ} {w : β → ℝ}

lemma System.sub (h : System d G L s) (ht : t ⊆ s) : System d G L t :=
  ⟨fun _ hi => h.dims (ht hi), fun _ _ _ hi hj hk => h.edges (ht hi) (ht hj) (ht hk)⟩

lemma System.after_cut (h : System (d + 1) G L s) (a : Form E) (ht : t ⊆ s)
    (ha : ∀ ⦃i⦄, i ∈ t → hit a (L i).1) :
    System d G (fun i => cut a (L i)) t := by
  refine ⟨fun _ hi => (h.dims (ht hi)).after_cut (ha hi), ?_⟩
  intro i j k hi hj hk e
  exact (h.edges (ht hi) (ht hj) (ht hk) e).imp_right fun f =>
    f.imp (fun g => g.after_cut (ha hi) (ha hj) (ha hk))
      (fun g => g.after_cut (ha hi) (ha hk) (ha hj))

lemma System.free (V : Global T) (h : System d G L s) (hw : ∀ i, 0 ≤ w i)
    (no : ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s → Edge (L i) (L j) (L k) → False) :
    ∑ i ∈ s, w i ≤ cost V G w s := by
  rw [← Finset.sum_coe_sort]
  apply Layer.free V (block G s) (fun i => w i.val) (fun _ => hw _)
  intro i j k e
  rcases h.edges i.property j.property k.property e with ⟨a, b⟩|g|g
  · exact ⟨Subtype.ext a, Subtype.ext b⟩
  · exact (no i.property j.property k.property g).elim
  · exact (no i.property k.property j.property g).elim

/-- The two classes are disjoint, and no edge in their union starts
in the first class and continues in the second. -/
def Separated (L : β → Flag E) (t u : Finset β) : Prop :=
  (∀ ⦃i⦄, i ∈ t → i ∈ u → False) ∧
    ∀ ⦃i j k⦄, i ∈ t → j ∈ u → k ∈ t ∨ k ∈ u → Edge (L i) (L j) (L k) → False

lemma System.split (V : Global T) (h : System d G L s) (hw : ∀ i, 0 ≤ w i)
    (ht : t ⊆ s) (hu : u ⊆ s) (sep : Separated L t u) :
    cost V G w t + cost V G w u ≤ cost V G w s := by
  obtain ⟨dis, no⟩ := sep
  let f : Fin 2 → Finset β := ![t, u]
  let v (i : Fin 2) := cost V G w (f i)
  have sub' (i : Fin 2) : f i ⊆ s := by fin_cases i; exact ht; exact hu
  have mem {a : Fin 2} {i} (hi : i ∈ f a) : i ∈ t ∨ i ∈ u := by
    fin_cases a
    · exact .inl hi
    · exact .inr hi
  have unique {a b : Fin 2} {i} (hi : i ∈ f a) (hi' : i ∈ f b) : a = b := by
    fin_cases a <;> fin_cases b
    · rfl
    · exact (dis hi hi').elim
    · exact (dis hi' hi).elim
    · rfl
  have mono {a b c : Fin 2} {i j k} (hi : i ∈ f a) (hj : j ∈ f b) (hk : k ∈ f c)
      (e : Edge (L i) (L j) (L k)) : a = b ∧ b = c := by
    have check : ∀ a b c : Fin 2, (a = 0 → b = 1 → False) → (b = 0 → c = 1 → False) →
        (c = 0 → a = 1 → False) → a = b ∧ b = c := by decide
    apply check
    · rintro rfl rfl; exact no hi hj (mem hk) e
    · rintro rfl rfl; exact no hj hk (mem hi) e.rotate
    · rintro rfl rfl; exact no hk hi (mem hj) e.rotate.rotate
  have proj (a b c : Fin 2) (i j k : β) (hi : i ∈ f a) (hj : j ∈ f b)
      (hk : k ∈ f c) (e : G.H i j k) : (independent (Fin 2)).H a b c := by
    rcases h.edges (sub' _ hi) (sub' _ hj) (sub' _ hk) e with ⟨rfl, rfl⟩|g|g
    · exact ⟨unique hi hj, unique hj hk⟩
    · exact mono hi hj hk g
    · obtain ⟨ac, cb⟩ := mono hi hk hj g
      exact ⟨ac.trans cb, cb.symm⟩
  have q := quotient V G w (independent (Fin 2)) s f v hw sub' proj (fun _ => le_rfl)
  rw [independent_price V _ (fun _ => cost_nonneg _ _ _ _), Fin.sum_univ_two] at q
  exact q

def keep (L : β → Flag E) (s : Finset β) (P : Flag E → Prop) : Finset β :=
  s.filter fun i => P (L i)

omit [FiniteDimensional F E] in
@[simp] lemma kept {P : Flag E → Prop} {i : β} : i ∈ keep L s P ↔ i ∈ s ∧ P (L i) :=
  Finset.mem_filter

omit [FiniteDimensional F E] in
lemma subset (L : β → Flag E) (s : Finset β) (P : Flag E → Prop) :
    keep L s P ⊆ s := Finset.filter_subset _ _

variable (V : Global T) (G : Model β) (w : β → ℝ) (L : β → Flag E) (s : Finset β)
    (a b : Form E) (χ : Space E → Prop)

def armPrice :=
  cost V G w (keep L s (High a b)) + cost V G w (keep L s (Low a b χ))

def center (selected : Prop → Prop) (X : Flag E) : Prop :=
  Core a b X ∧ selected (χ X.1)

def part (i : Fin 3) (X : Flag E) : Prop := Read a b χ i X ∧ (i = 0 → χ X.1)

def weights : Fin 3 → ℝ :=
  ![∑ i ∈ keep L s (center a b χ id), w i,
    armPrice V G w L s a b χ, armPrice V G w L s b a χ]

omit [FiniteDimensional F E] in
lemma weights_nonneg (hw : ∀ i, 0 ≤ w i) (i : Fin 3) :
    0 ≤ weights V G w L s a b χ i := by
  fin_cases i
  · exact Finset.sum_nonneg fun i _ => hw i
  all_goals exact add_nonneg (cost_nonneg _ _ _ _) (cost_nonneg _ _ _ _)

variable {G w L s}

lemma System.arm_separated (h : System d G L s) :
    Separated L (keep L s (Low a b χ)) (keep L s (High a b)) := by
  constructor
  · intro i hi hi'
    exact (kept.mp hi).2.1 ((kept.mp hi').2.1.mono (h.dims (kept.mp hi).1).1)
  · intro i j k hi hj _ e
    exact (kept.mp hi).2.1 ((kept.mp hj).2.1.mono e.next)

lemma armValue (h : System d G L s) (hw : ∀ i, 0 ≤ w i) :
    armPrice V G w L s a b χ ≤ cost V G w (keep L s (Arm a b χ)) := by
  rw [armPrice, add_comm]
  refine (h.sub (subset _ _ _)).split V hw ?_ ?_ (h.arm_separated a b χ)
  · exact fun i hi => kept.mpr ⟨(kept.mp hi).1, .inr (kept.mp hi).2⟩
  · exact fun i hi => kept.mpr ⟨(kept.mp hi).1, .inl (kept.mp hi).2⟩

lemma centerValue (p : Prop → Prop) (h : System d G L s) (hw : ∀ i, 0 ≤ w i) :
    ∑ i ∈ keep L s (center a b χ p), w i ≤ cost V G w (keep L s (center a b χ p)) := by
  apply (h.sub (subset _ _ _)).free V hw
  intro i j k hi hj hk e
  exact incompatible e (kept.mp hi).2.1 (kept.mp hj).2.1.2.2 (kept.mp hk).2.1

def claimed (X : Flag E) : Prop := ∃ i, part a b χ i X

lemma signedValue (h : System d G L s) (hw : ∀ i, 0 ≤ w i) :
    signed.price V (weights V G w L s a b χ) ≤ cost V G w (keep L s (claimed a b χ)) := by
  apply quotient V G w signed _ (fun i => keep L s (part a b χ i)) _ hw
  · exact fun i j hj => kept.mpr ⟨(kept.mp hj).1, i, (kept.mp hj).2⟩
  · intro r t u i j k hi hj hk e
    obtain ⟨i', a', _⟩ := kept.mp hi
    obtain ⟨j', b', _⟩ := kept.mp hj
    obtain ⟨k', c', _⟩ := kept.mp hk
    rcases h.edges i' j' k' e with ⟨rfl, rfl⟩|g|g
    · exact diagonal a' b' c'
    · exact project g (h.dims i').1 (h.dims j').1 (h.dims k').1 a' b' c'
    · have swap : ∀ i j k : Fin 3, Ak 2 i k j → Ak 2 i j k := by unfold Ak; decide
      exact swap _ _ _ (project g (h.dims i').1 (h.dims k').1 (h.dims j').1 a' c' b')
  · intro i
    fin_cases i
    · refine (centerValue V a b χ id h hw).trans (cost_mono _ _ _ ?_)
      exact fun _ hi => kept.mpr ⟨(kept.mp hi).1, (kept.mp hi).2.1, fun _ => (kept.mp hi).2.2⟩
    · refine (armValue V a b χ h hw).trans (cost_mono _ _ _ ?_)
      exact fun _ hi => kept.mpr ⟨(kept.mp hi).1, (kept.mp hi).2, by simp⟩
    · refine (armValue V b a χ h hw).trans (cost_mono _ _ _ ?_)
      exact fun _ hi => kept.mpr ⟨(kept.mp hi).1, (kept.mp hi).2, by simp⟩

def active (a : Form E) (X : Flag E) := hit a X.2

lemma System.center_separated (h : System d G L s) :
    Separated L (keep L s (center a b χ Not)) (keep L s (claimed a b χ)) := by
  constructor
  · intro i hi hj
    obtain ⟨_, r, g⟩ := kept.mp hi
    obtain ⟨_, _, l, p⟩ := kept.mp hj
    exact g (p (r.zero l))
  · intro i j k hi hj hk e
    obtain ⟨_, r, g⟩ := kept.mp hi
    obtain ⟨j', _, l, _⟩ := kept.mp hj
    apply g
    rcases hk with hk|hk
    · exact (coherent (χ := χ) (k := 0) e r (h.dims j').1 l (kept.mp hk).2.1).1
    · obtain ⟨_, _, m, _⟩ := kept.mp hk
      exact (coherent e r (h.dims j').1 l m).1

/-- The estimate before any of the three rows has been averaged. -/
theorem value (h : System d G L s) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ keep L s (center a b χ Not), w i) + signed.price V (weights V G w L s a b χ) ≤
      cost V G w (keep L s (active (a + b))) := by
  refine (add_le_add (centerValue V a b χ Not h hw) (signedValue V a b χ h hw)).trans ?_
  refine (h.sub (subset _ _ _)).split V hw ?_ ?_ (h.center_separated a b χ)
  · exact fun i hi => kept.mpr ⟨(kept.mp hi).1, (kept.mp hi).2.1.2.2⟩
  · intro i hi
    obtain ⟨hi', _, r, _⟩ := kept.mp hi
    exact kept.mpr ⟨hi', r.active (h.dims hi').1⟩

end Shannon.Layer.Active

/-!
## Probabilities of binary tests and averaging valuations
-/

namespace Shannon.Layer.Active
open Tensor Target Flags
variable {T : Graph}
open scoped Classical BigOperators

variable {β γ : Type}

def ind (P : Prop) := if P then (1 : ℝ) else 0

lemma ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> simp [ind, h]

lemma ind_not (P : Prop) : ind (¬P) = 1 - ind P := by
  by_cases h : P <;> simp [ind, h]

lemma mean_nonneg [Fintype γ] (f : γ → ℝ) (h : ∀ i, 0 ≤ f i) : 0 ≤ 𝔼 i, f i :=
  Finset.expect_nonneg fun i _ => h i

lemma mean_le [Fintype γ] {f g : γ → ℝ} (h : ∀ i, f i ≤ g i) :
    𝔼 i, f i ≤ 𝔼 i, g i := Finset.expect_le_expect fun i _ => h i

lemma mean_eq [Fintype γ] {f g : γ → ℝ} (h : ∀ i, f i = g i) :
    𝔼 i, f i = 𝔼 i, g i := Finset.expect_congr rfl fun i _ => h i

lemma price_mean [Fintype γ] [Nonempty γ] [Fintype β] [Nonempty β]
    (V : Global T) (M : Model β) (W : γ → β → ℝ) (hW : ∀ i j, 0 ≤ W i j) :
    M.price V (fun j => 𝔼 i, W i j) ≤ 𝔼 i, M.price V (W i) := by
  have hc : 0 < (Fintype.card γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hc
  rw [← M.scale V _ hc.le, Fintype.card_mul_expect]
  simp_rw [Fintype.card_mul_expect]
  exact price_sum _ _ _ _ hW

lemma three_means {δ : Type} [Fintype δ] [Nonempty δ] [Fintype γ]
    [Nonempty γ] [Fintype β] [Nonempty β]
    (V : Global T) (M : Model β) (W : γ → γ → δ → β → ℝ)
    (hW : ∀ a b c i, 0 ≤ W a b c i) {v : β → ℝ}
    (hv : ∀ i, v i ≤ 𝔼 a, 𝔼 b, 𝔼 c, W a b c i) :
    M.price V v ≤ 𝔼 a, 𝔼 b, 𝔼 c, M.price V (W a b c) := by
  have h (a b : γ) (i : β) := mean_nonneg (fun c => W a b c i) (fun _ => hW _ _ _ _)
  have g (a : γ) (i : β) := mean_nonneg (fun b => 𝔼 c, W a b c i) (fun _ => h _ _ _)
  refine (M.mono V (fun i => mean_nonneg _ (fun _ => g _ _)) hv).trans ?_
  refine (price_mean V M (fun a i => 𝔼 b, 𝔼 c, W a b c i) g).trans (mean_le fun a => ?_)
  refine (price_mean V M (fun b i => 𝔼 c, W a b c i) (h a)).trans (mean_le fun b => ?_)
  exact price_mean _ _ _ (hW a b)

variable {E : Type} [AddCommGroup E] [Module F E]

lemma mass_mean [Fintype γ] (w : β → ℝ) (L : β → Flag E) (s : Finset β)
    (P : γ → Flag E → Prop) {p : ℝ} (hp : ∀ i ∈ s, 𝔼 a, ind (P a (L i)) = p) :
    𝔼 a, ∑ i ∈ keep L s (P a), w i = p * ∑ i ∈ s, w i := by
  simp only [keep, Finset.sum_filter]
  rw [Finset.expect_sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← hp i hi, Finset.expect_mul]
  apply mean_eq
  intro a
  by_cases ha : P a (L i) <;> simp [ind, ha]

lemma mass_three {δ : Type} [Fintype δ] [Fintype γ] (w : β → ℝ) (L : β → Flag E) (s : Finset β)
    (P : γ → γ → δ → Flag E → Prop) {p : ℝ}
    (hp : ∀ i ∈ s, 𝔼 a, 𝔼 b, 𝔼 c, ind (P a b c (L i)) = p) :
    𝔼 a, 𝔼 b, 𝔼 c, ∑ i ∈ keep L s (P a b c), w i = p * ∑ i ∈ s, w i := by
  simp only [keep, Finset.sum_filter]
  simp_rw [Finset.expect_sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← hp i hi]
  simp_rw [Finset.expect_mul]
  refine mean_eq fun a => mean_eq fun b => mean_eq fun c => ?_
  by_cases h : P a b c (L i) <;> simp [ind, h]

variable [Finite E]

lemma prob_miss {D : Space E} {d : ℕ} (hd : Module.finrank F D = d) :
    𝔼 a : Form E, ind (¬ hit a D) = 1 / 2 ^ d := by
  let r (f : Form E) := f.comp D.subtype
  let N (h : Form D) := ∑ f : Form E, if r f = h then (1 : ℝ) else 0
  have same (h : Form D) : N 0 = N h := by
    obtain ⟨g, hg⟩ := h.exists_extend
    refine Fintype.sum_equiv (Equiv.addRight g) _ _ fun f => ?_
    change (if r f = 0 then (1 : ℝ) else 0) = if r (f + g) = h then 1 else 0
    have e : r (f + g) = r f + h := by rw [← hg]; rfl
    simp [e]
  have card : Fintype.card (D →ₗ[F] F) = 2 ^ d := by
    rw [Module.card_eq_pow_finrank (K := F), Module.finrank_linearMap,
      Module.finrank_self, hd]
    rw [Nat.mul_one, show Fintype.card F = 2 from ZMod.card 2]
  have total : 2 ^ d * N 0 = (Fintype.card (Form E) : ℝ) := by
    calc
      _ = ∑ _ : D →ₗ[F] F, N 0 := by simp [card]
      _ = ∑ h : D →ₗ[F] F, N h := Finset.sum_congr rfl fun h _ => same h
      _ = _ := by unfold N; rw [Finset.sum_comm]; simp
  have iff (a : Form E) : ¬ hit a D ↔ r a = 0 := by
    constructor
    · intro h; exact LinearMap.ext fun x => miss h x.property
    · intro h g; apply g; intro x hx; exact DFunLike.congr_fun h ⟨x, hx⟩
  simp_rw [ind, iff, Finset.expect_eq_sum_div_card, Finset.card_univ]
  change N 0 / (Fintype.card (Form E) : ℝ) = _
  have hc : 0 < (Fintype.card (Form E) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  field_simp
  rw [mul_comm, total]

lemma prob_hit {D : Space E} {d : ℕ} (hd : Module.finrank F D = d) :
    𝔼 a : Form E, ind (hit a D) = 1 - 1 / 2 ^ d := by
  have h := prob_miss hd
  simp_rw [ind_not, Finset.expect_sub_distrib, Fintype.expect_const] at h
  linarith

lemma prob_core {X : Flag E} {d : ℕ} (hd : Dims d X) :
    𝔼 a : Form E, 𝔼 b : Form E, ind (Core a b X) = (1 / 2 ^ d) ^ 2 / 2 := by
  let f (a : Form E) := ind (¬ hit a X.1)
  let g (b : Form E) := ind (¬ hit b X.1) - ind (¬ hit b X.2)
  have eq (a b : Form E) : ind (Core a b X) = f a * g (a + b) := by
    by_cases ha : hit a X.1
    · simp [f, ind, Core, ha]
    have hb : ¬hit b X.1 ↔ ¬hit (a + b) X.1 := by
      refine ⟨add_miss ha, fun h => ?_⟩
      simpa only [← add_assoc, double, zero_add] using add_miss ha h
    by_cases h : hit (a + b) X.1
    · simp [f, g, Core, ind, ha, hb, h, h.mono hd.1]
    by_cases h' : hit (a + b) X.2 <;> simp [f, g, Core, ind, ha, hb, h, h']
  have eq' (a : Form E) : (𝔼 b, ind (Core a b X)) = 𝔼 c, f a * g c :=
    Fintype.expect_equiv (Equiv.addLeft a) _ _ (eq a)
  simp_rw [eq']
  rw [← Fintype.expect_mul_expect]
  unfold f g
  rw [Finset.expect_sub_distrib, prob_miss hd.2.1, prob_miss hd.2.2, pow_succ]
  ring

end Shannon.Layer.Active
