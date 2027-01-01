module

public import Shannon.ChainRows
public import Shannon.NormalPrice

@[expose] public section

/-!
# A pair of insertion rows

At the insertion, either row may vanish on the binary space.
The two rows together must have rank one there. At the other
end of a block we allow a choice of tests on the final rows.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Twin
open Tensor Target Flags Axial
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {d j n r : ℕ}

abbrev Test (E : Type) [AddCommGroup E] [Module F E] := Rows E → Flag E → Prop

def route (P : Test E) : ℕ → Test E
  | 0, A, X => P A X
  | r + 1, A, X => ¬hit (A 0) X.2 ∨ (hit (A 0) X.1 ∧ route P r (next A) (cut (A 0) X))

/-- The last cut is allowed to miss the lower space. -/
def late (P : Test E) (A : Rows E) (X : Flag E) := P (next A) (cut (A 0) X)

def steps (Q : Test E) : ℕ → Test E
  | 0, A, X => Q A X
  | r + 1, A, X => hit (A 0) X.1 ∧ steps Q r (next A) (cut (A 0) X)

def one (a b : Form E) (X : Flag E) :=
  (¬hit a X.1 ∧ hit b X.1) ∨ (hit a X.1 ∧ ¬hit b X.1)

def insert (Q : Test E) (A : Rows E) (X : Flag E) : Prop :=
  one (A 0) (A 1) X ∧ late Q (next (next A)) (cut (A 1) (cut (A 0) X))

/-- The prefix and the insertion determine which marks can appear.
The last cut affects the credit, independently of this event. -/
def eligible (r : ℕ) := steps (fun A (X : Flag E) => one (A 0) (A 1) X) r

def pick (Q : Test E) (r : ℕ) := steps (insert Q) r

variable {P Q : Test E}

omit [Finite E] in
lemma Below.conflict {C X Y : Flag E} {A : Rows E}
    (h : Chain.Below C X Y) (hc : pick Q (r + 1) A C)
    {P' : Test E} (hx : route (late P) r A X) (hy : route (late P') r A Y)
    (ha : ∀ B Z, P B Z → hit (B 0) Z.2)
    (hb : ∀ B Z, P' B Z → hit (B 1) Z.2) : False := by
  induction r generalizing C X Y A with
  | zero =>
    have eq := (h.span ▸ le_sup_left : X.2 ≤ C.1)
    have eq' := (h.span ▸ le_sup_right : Y.2 ≤ C.1)
    have tx : hit (A 1) (X.2 ⊓ (A 0).ker) := ha _ _ hx
    have ty : hit (A 2) (Y.2 ⊓ (A 0).ker) := hb _ _ hy
    rcases hc.2.1 with p | p
    · exact p.1 (tx.mono (inf_le_inf_right _ eq))
    · exact p.2 (ty.mono (inf_le_inf_right _ eq'))
  | succ r ih =>
    change hit (A 0) C.1 ∧ pick Q (r + 1) (next A) (cut (A 0) C) at hc
    rw [route] at hx hy
    rcases hx with hx | ⟨hx, hx'⟩
    · rcases hy with hy | hy
      · exact hc.1 (by rw [← h.span]; exact sup_le (miss hx) (miss hy))
      · exact hx ((hit.mono hy.1 (h.equal.symm.le)).mono h.left)
    · rcases hy with hy | hy
      · exact hy ((hx.mono h.equal.le).mono h.right)
      · exact ih (h.cut hx) hc.2 hx' hy.2

lemma one.dim {a b : Form E} {X : Flag E} (p : one a b X)
    (h : Module.finrank F X.1 = d + 1) :
    Module.finrank F (cut b (cut a X)).1 = d := by
  rcases p with p | p
  · change Module.finrank F ((X.1 ⊓ a.ker) ⊓ b.ker : Space E) = d
    rw [inf_eq_left.mpr (miss p.1)]
    exact rank_cut p.2 h
  · change Module.finrank F ((X.1 ⊓ a.ker) ⊓ b.ker : Space E) = d
    rw [inf_eq_left.mpr (inf_le_left.trans (miss p.2))]
    exact rank_cut p.1 h

lemma one.prob {X : Flag E} (h : Module.finrank F X.1 = d) :
    𝔼 a, 𝔼 b, ind (one a b X) = 2 * dyad d * (1 - dyad d) := by
  have eq (a b : Form E) :
      ind (one a b X) = ind (hit a X.1) * ind (¬hit b X.1) +
        ind (¬hit a X.1) * ind (hit b X.1) := by
    by_cases ha : hit a X.1 <;> by_cases hb : hit b X.1 <;> simp [ind, one, ha, hb]
  simp_rw [eq, Finset.expect_add_distrib, ← Fintype.expect_mul_expect, prob_hit h, prob_miss h]
  unfold dyad
  ring

def Chance (j : ℕ) (Q : Test E) (p : ℝ) : Prop :=
  ∀ ⦃n⦄, 1 < n → ∀ ⦃X⦄, Module.finrank F (X : Flag E).1 = j →
    𝔼 A : Draw E n, ind (Q (read A) X) = p

lemma eligible_prob {X : Flag E} (hn : r + 4 < n)
    (h : Module.finrank F X.1 = j + 2 + r) :
    𝔼 A : Draw E n, ind (eligible r (read A) X) = 2 * dyad (j + 2) * product (j + 2) r := by
  induction r generalizing X n with
  | zero =>
    obtain _|_|n := n
    · omega
    · omega
    rw [first_row _ (fun A => ind (eligible 0 A X))]
    have ee (a : Form E) := first_row n (fun B => ind (eligible 0 (prepend a B) X))
    simp_rw [ee]
    change (𝔼 a, 𝔼 b, 𝔼 _ : Draw E n, ind (one a b X)) = _
    simp only [Fintype.expect_const, one.prob h, product]
  | succ r ih =>
    obtain _|n := n
    · omega
    rw [← Nat.add_assoc] at h
    rw [first_row n (fun A => ind (eligible (r + 1) A X))]
    have eq (a : Form E) :
        (𝔼 B : Draw E n, ind (eligible (r + 1) (prepend a (read B)) X)) =
        ind (hit a X.1) * (2 * dyad (j + 2) * product (j + 2) r) := by
      change (𝔼 B : Draw E n, ind (hit a X.1 ∧ eligible r (read B) (cut a X))) = _
      by_cases ha : hit a X.1
      · simp only [ha, true_and, ih (n := n) (by omega) (X := cut a X) (rank_cut ha h)]
        simp [ind]
      · simp [ind, ha]
    simp_rw [eq, ← Finset.expect_mul, prob_hit h]
    rw [product.eq_2 (j + 2) r]
    unfold dyad
    ring

end Shannon.Layer.Active.Chain.Twin

/-!
## From a terminal test to a bound at every rank

A terminal test specifies how to treat a flag and a mark after
the last cut. A plan records the resulting lower bound uniformly
in the number of preceding cuts. The two rows may be used one
at a time or together.
-/

namespace Shannon.Layer.Active.Chain.Twin
open Tensor Target Flags Axial
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {β : Type} {G : Model β}
  {L : β → Flag E} {s m : Finset β} {w : β → ℝ} {V : Global cap} {d j n r k : ℕ}

variable {c u₀ : ℝ}

def test (P : Test E) (L : β → Flag E) (s : Finset β) (a : Form E) (r : ℕ) (A : Rows E) :=
  keep (fun i => cut a (L i)) (keep L s (front a)) (route P r A)

omit [Finite E] in
lemma test_front (P : Test E) (L : β → Flag E) (s : Finset β) (a : Form E) (r : ℕ) (A : Rows E) :
    test P L s a r A ⊆ keep L s (front a) := subset _ _ _

omit [Finite E] in
lemma advance {P : Test E} {A : Rows E} {a : Form E} {i : β}
    (hi : i ∈ test P L s a r A) : i ∈ keep L s (route P (r + 1) (prepend a A)) := by
  obtain ⟨hi, p⟩ := kept.mp hi
  exact kept.mpr ⟨(kept.mp hi).1, .inr ⟨(kept.mp hi).2, p⟩⟩

/-- A flag earns the increment δ only if every prefix row hits its
remaining lower space. A mark keeps its original weight. -/
def bid (L : β → Flag E) (s : Finset β) (r : ℕ) (A : Rows E) (w : β → ℝ) (δ : ℝ) (i : β) :=
  if i ∈ s ∧ steps (fun _ _ => True) r A (L i) then (1 + δ) * w i else w i

variable {δ : ℝ}

omit [Finite E] in
lemma bid_pos {A : Rows E} (hw : ∀ i, 0 ≤ w i) (hδ : 0 ≤ δ) (i : β) :
    0 ≤ bid L s r A w δ i := by
  unfold bid
  have := hw i
  split <;> positivity

omit [Finite E] in
lemma bid_succ (a : Form E) (A : Rows E) :
    bid L s (r + 1) (prepend a A) w δ =
      bid (fun i => cut a (L i)) (keep L s (front a)) r A w δ := by
  funext i
  unfold bid
  congr 1
  simp only [kept, steps, and_assoc]
  rfl

lemma cut_mean (hδ : 0 ≤ δ) {P : Test E} (hd : 6 ≤ d) (hg : Symm G) (h : Linked d G L s m)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i)
    (Q : Rows E → Finset β) (charge : Rows E → ℝ)
    (sub : ∀ A, Q A ⊆ m)
    (permitted : ∀ A, u₀ = normalRate V / den d ∨
      (Flat E k V d u₀ ∧ ∀ ⦃i⦄, i ∈ Q A → hit (A 0) (L i).1))
    (ih : ∀ a, c * (∑ i ∈ keep L s (front a), w i) ≤
      𝔼 B : Draw E n, (cost V G (bid (fun i => cut a (L i))
        (keep L s (front a)) r (read B) w δ) (test P L s a r (read B) ∪ Q (prepend a (read B))) -
        charge (prepend a (read B)))) :
    evolve d c u₀ * (∑ i ∈ s, w i) ≤
      𝔼 A : Draw E (n + 1), (cost V G (bid L s (r + 1) (read A) w δ)
        (keep L s (route P (r + 1) (read A)) ∪ Q (read A)) -
        charge (read A)) := by
  have h₁ := mass_mean w L s front (p := 1 - dyad d) (fun _ hi => prob_hit (h.flags.dims hi).2.1)
  have h₂ := mass_mean w L s missed (p := dyad (d + 1))
    (fun _ hi => prob_miss (h.flags.dims hi).2.2)
  let f (A : Rows E) := cost V G (bid L s (r + 1) A w δ)
    (keep L s (route P (r + 1) A) ∪ Q A) - charge A
  rw [first_row n f]
  refine le_trans (b := c * (𝔼 a, ∑ i ∈ keep L s (front a), w i) +
      u₀ * (𝔼 a, ∑ i ∈ keep L s (missed a), w i))
    (by rw [h₁, h₂]; unfold evolve; exact le_of_eq (by ring)) ?_
  rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_add_distrib]
  apply mean_le
  intro a
  rw [← Fintype.expect_const (ι := Draw E n) (u₀ * (∑ i ∈ keep L s (missed a), w i))]
  refine (add_le_add (ih a) le_rfl).trans ?_
  rw [← Finset.expect_add_distrib]
  apply mean_le
  intro B
  let A := read B
  let v := bid (fun i => cut a (L i)) (keep L s (front a)) r A w δ
  have hv : ∀ i, 0 ≤ v i := bid_pos hw hδ
  have eq : ∑ i ∈ keep L s (missed a), w i = ∑ i ∈ keep L s (missed a), v i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have e : i ∉ keep L s (front a) := fun t =>
      (kept.mp hi).2 (((kept.mp t).2 : hit a _).mono (h.flags.dims (kept.mp t).1).1)
    simp [v, bid, e]
  have sp : cost V G v (test P L s a r A ∪ Q (prepend a A)) +
      u₀ * (∑ i ∈ keep L s (missed a), w i) ≤
      cost V G v (keep L s (missed a) ∪ (test P L s a r A ∪ Q (prepend a A))) := by
    rw [eq]
    rcases permitted (prepend a A) with e | e
    · rw [e]
      exact (h.attach hg (test_front P L s a r A) (sub (prepend a A))).normal_charge V hg hv hd
        (h.flags.sub (subset _ _ _))
    exact h.split V p hg hv (test_front P L s a r A) (sub (prepend a A)) (.inr e)
  have incl : keep L s (missed a) ∪ (test P L s a r A ∪ Q (prepend a A)) ⊆
      keep L s (route P (r + 1) (prepend a A)) ∪ Q (prepend a A) := by
    intro i hi
    rcases Finset.mem_union.mp hi with mi | hi
    · exact Finset.mem_union_left _ (kept.mpr ⟨(kept.mp mi).1, .inl (kept.mp mi).2⟩)
    · exact (Finset.union_subset_union (fun _ => advance) (Finset.Subset.refl _)) hi
  unfold f
  rw [sub_add_eq_add_sub, bid_succ]
  exact sub_le_sub (sp.trans (cost_mono V G v incl)) le_rfl

/-! ## One active row and two simultaneous active rows -/

variable {g z : ℝ}

variable {P Q : Test E}

def Terminal (k j : ℕ) (V : Global cap) (P Q : Test E) (g z : ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s m : Finset β⦄ ⦃w : β → ℝ⦄ ⦃n⦄,
    Marked (j + 1) G L s m → Scope (some k) G L s → (∀ i, 0 ≤ w i) → 2 < n →
    g * (∑ i ∈ s, w i) ≤ 𝔼 A : Draw E n,
      (cost V G w (keep L s (late P (read A)) ∪ keep L m (late Q (read A))) -
          z * (∑ i ∈ m, w i))

structure Plan (k j : ℕ) (V : Global cap) (P Q : Test E) (D z : ℝ) : Prop where
  pos : 0 ≤ D
  last : Terminal k j V P Q (reserve D (j + 1)) z
  value : ∀ d, j + 1 ≤ d → Flat E k V d (reserve D d)

lemma plan (H : Terminal k j V P Q g z) (hg : 0 ≤ g) :
    Plan k j V P Q ((1 - dyad (j + 2)) * g) z := by
  refine ⟨mul_nonneg (divisor _).le hg, by rwa [reserve_zero], ?_⟩
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    rw [reserve_zero]
    intro β G L s w f p hw
    have a : Marked (j + 1) G L s ∅ :=
      ⟨f, fun _ _ hi => by simp at hi, fun _ hi => by simp at hi, fun _ _ _ hi => by simp at hi⟩
    have h := H a p hw (by decide : 2 < 3)
    simp only [keep, Finset.filter_empty, Finset.union_empty, Finset.sum_empty,
      mul_zero, sub_zero] at h
    exact h.trans ((mean_le fun _ => cost_mono V G w (Finset.filter_subset _ _)).trans
      (Fintype.expect_const _).le)
  | succ d _ ih => exact Flat.lift ih

def flagOne (l : ℕ) (A : Rows E) := active (A l)
def markOne (l : ℕ) (A : Rows E) := front (A l)
def flagTwo (A : Rows E) (X : Flag E) := hit (A 0) X.2 ∧ hit (A 1) X.2
def markTwo (A : Rows E) (X : Flag E) := hit (A 0) X.1 ∧ hit (A 1) X.1
def allowed (A : Rows E) (X : Flag E) := hit (A 0) X.1 ∨ hit (A 1) X.1

lemma mean_two (hn : 1 < n) (f : Form E → Form E → ℝ) :
    (𝔼 A : Draw E n, f (read A 0) (read A 1)) = 𝔼 a, 𝔼 b, f a b := by
  obtain _|_|n := n
  · omega
  · omega
  rw [first_row _ (fun A => f (A 0) (A 1))]
  change (𝔼 a, 𝔼 B : Draw E (n + 1), f a (read B 0)) = _
  exact mean_eq fun a => by
    rw [first_row _ (fun B => f a (B 0))]
    exact mean_eq fun b => Fintype.expect_const (ι := Draw E n) (f a b)

lemma mean_one (hn : 1 < n) (hl : d ≤ 1) (f : Form E → ℝ) :
    (𝔼 A : Draw E n, f (read A d)) = 𝔼 a, f a := by
  interval_cases d
  · simpa using mean_two (E := E) hn (fun a _ => f a)
  · simpa using mean_two (E := E) hn (fun _ b => f b)

lemma one_chance (E : Type) [AddCommGroup E] [Module F E] [Finite E] (j : ℕ) (hd : d ≤ 1) :
    Chance j (markOne (E := E) d) (1 - dyad j) := by
  intro n hn X h
  exact (mean_one hn hd (fun a => ind (hit a X.1))).trans (prob_hit h)

lemma shear (f : Form E → Form E → ℝ) :
    (𝔼 a, 𝔼 b, f (a + b) a) = 𝔼 a, 𝔼 b, f a b := by
  have e (a : Form E) : (𝔼 b, f (a + b) a) = 𝔼 b, f b a :=
    Fintype.expect_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
  simp_rw [e]
  rw [Finset.expect_comm]

end Shannon.Layer.Active.Chain.Twin
