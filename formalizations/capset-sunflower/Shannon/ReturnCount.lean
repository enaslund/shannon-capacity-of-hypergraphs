module

public import Shannon.ReturnInitial
public import Shannon.ReturnStart
public import Shannon.TwinWords

@[expose] public section

/-!
# Charging two cuts and counting returns

Begin with a bound for a marked family on either activation row.
To use both cuts together, separate the flags that wait from those
that join a cut or return. The term `net` subtracts the contribution
of the marks.
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators

open Chain Chain.Twin

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {β : Type} {G : Model β}
  {L : β → Flag E} {s m : Finset β} {w : β → ℝ} {V : Global cap} {d j n k : ℕ} {g : ℝ}
  {P Q : Test E} {l : ℝ}

def extra (P : Test E) (A : Rows E) (X : Flag E) := P A (X.1, X.1)

def stage (V : Global cap) (j : ℕ) (G : Model β) (w : β → ℝ) (L : β → Flag E)
    (s m t : Finset β) (P Q : Test E) (A : Rows E) :=
  net V j G w (keep L s (P A) ∪ keep L t (extra P A)) (keep L m (Q A))

structure TestBound (k j : ℕ) (V : Global cap) (P Q : Test E) (g l : ℝ) : Prop where
  mono : ∀ ⦃A X Y⦄, P A X → X.2 ≤ Y.2 → P A Y
  value : ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s m t : Finset β⦄
    ⦃x : β → Prop⦄ ⦃f : β → E⦄ ⦃r : Form E⦄ ⦃w : β → ℝ⦄ ⦃n⦄,
    Pack j G L s m t x f r → Charts k G L s x → (∀ i, 0 ≤ w i) → 1 < n →
    g * (∑ i ∈ s, w i) + l * (∑ i ∈ t, w i) ≤
      𝔼 A : Draw E n, stage V j G w L s m t P Q (read A)

lemma basic (H : Bound E k V j g l) (hd : d ≤ 1) :
    TestBound k j V (flagOne (E := E) d) (markOne d) g l := by
  refine ⟨fun _ _ _ p e => hit.mono p e, ?_⟩
  intro β G L s m t x f r w n h p hw hn
  let C (a : Form E) := net V j G w (keep L s (active a) ∪ keep L t (front a)) (keep L m (front a))
  change _ ≤ 𝔼 A : Draw E n, C (read A d)
  rw [mean_one hn hd C]
  simp only [C, net, Finset.expect_sub_distrib, ← Finset.mul_expect]
  have e := mass_mean w L m front (p := 1 - 1 / 2 ^ j) (fun _ hi => prob_hit (h.base.dim hi))
  rw [e, le_sub_iff_add_le, ← mul_assoc, add_right_comm]
  have eq (a : Form E) : total L s m t a =
      keep L s (active a) ∪ keep L t (front a) ∪ keep L m (front a) := by
    rw [total, selected, Finset.union_right_comm]
    rfl
  simpa only [eq] using H h p hw

/-! ## Charging both cuts at the same activation rows -/

lemma TestBound.plain (H : TestBound k j V P Q g l) (h : System j G L s)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i) (hn : 1 < n) :
    g * (∑ i ∈ s, w i) ≤ 𝔼 A : Draw E n, cost V G w (keep L s (P (read A))) := by
  have u : Marked j G L s ∅ := ⟨h, by simp, by simp, by simp⟩
  have v : Pack j G L s ∅ ∅ (fun _ => True) (fun _ => 0) 0 :=
    ⟨u, (p k rfl).1, by simp, by simp, by simp, by simp, by simp⟩
  have c (y : β → Prop) : Charts k G L s y :=
    ⟨p.sub (Finset.filter_subset _ _), p.sub (Finset.filter_subset _ _)⟩
  simpa only [stage, net, Finset.sum_empty, mul_zero, add_zero, sub_zero, keep,
    Finset.filter_empty, Finset.union_empty] using H.value v (c _) hw hn

/-- Flags missed by both rows can try again at the same rank. -/
lemma TestBound.wait (H : TestBound k j V P Q g l) (h : System (j + 1) G L s)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i) (hn : 1 < n) :
    den j * g / den (j + 1) * (∑ i ∈ s, w i) ≤
      𝔼 A : Draw E n, cost V G w (keep L s (P (read A))) := by
  refine lift_test (fun A : Draw E n => P (read A))
    (fun _ _ _ x y => H.mono x y) ?_ h p hw
  intro L s f r
  rw [mul_div_cancel_left₀ _ (den_pos j).ne']
  exact H.plain f r hw hn

def trial (V : Global cap) (G : Model β) (w : β → ℝ) (L : β → Flag E)
    (s m : Finset β) (P Q : Test E) (A : Rows E) :=
  cost V G w (keep L s (late P A) ∪ keep L m (late Q A))

lemma TestBound.join (H : TestBound k j V P Q g l)
    (mono : ∀ ⦃A X Y⦄, Q A X → X.1 ≤ Y.1 → Q A Y) (h : Marked (j + 1) G L s m)
    (hm : ∀ i ∈ m, (L i).2 = (L i).1)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i) (a r : Form E) (A : Rows E) :
    cost V G w (keep L (keep L s (pending a r)) (P A)) +
      stage V j G w (after a r L) (keep L s (joins a r)) (keep L m (ready a r))
        (keep L s (Fresh a r)) P Q A +
        markRate V j * (∑ i ∈ keep (after a r L) (keep L m (ready a r)) (Q A), w i) ≤
      trial V G w L s m P Q (prepend a A) := by
  have hg := (p k rfl).1
  let B := keep L s (pending a r)
  let C := keep L s (joins a r)
  let T := keep L s (Fresh a r)
  let M := keep L m (ready a r)
  let F := after a r L
  let D := keep F C (P A) ∪ keep F T (extra P A) ∪ keep F M (Q A)
  have sub : D ⊆ C ∪ M ∪ T := by
    unfold D
    rw [Finset.union_right_comm]
    exact Finset.union_subset_union (Finset.union_subset_union (subset _ _ _) (subset _ _ _))
      (subset _ _ _)
  have e : keep F M (Q A) ⊆ keep L m (late Q (prepend a A)) := by
    intro i hi
    obtain ⟨mi, u⟩ := kept.mp hi
    obtain ⟨mi, v⟩ := kept.mp mi
    refine kept.mpr ⟨mi, mono (A := A) (Y := cut a (L i)) u ?_⟩
    by_cases f : front a (L i)
    · rw [show F i = cut a (L i) from full r f]
    rw [show F i = cut r (L i) from backup r f (hm i mi)]
    exact inf_le_left.trans (le_inf le_rfl (miss f))
  have subset₁ : keep L B (P A) ⊆ keep L s (late P (prepend a A)) := by
    intro i hi
    obtain ⟨hi, q⟩ := kept.mp hi
    obtain ⟨si, y⟩ := kept.mp hi
    exact kept.mpr ⟨si, H.mono (Y := cut a (L i)) q (le_inf le_rfl (miss y.1))⟩
  have subset₂ : keep F C (P A) ∪ keep F T (extra P A) ⊆ keep L s (late P (prepend a A)) := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨hi, q⟩ := kept.mp hi
      obtain ⟨si, y⟩ := kept.mp hi
      have u := (h.flags.dims si).1
      refine kept.mpr ⟨si, H.mono (Y := cut a (L i)) q ?_⟩
      rcases y with y | y
      · rw [show F i = cut a (L i) from full r y]
      rw [show F i = cut r (L i) from blank r u y.1]
      exact inf_le_left.trans (le_inf le_rfl (miss y.1))
    obtain ⟨hi, q⟩ := kept.mp hi
    obtain ⟨si, y⟩ := kept.mp hi
    unfold extra at q
    rw [show F i = L i from y.out] at q
    exact kept.mpr ⟨si, H.mono (Y := cut a (L i)) q (le_inf (h.flags.dims si).1 (miss y.1))⟩
  have v := isolated h hg a r
  unfold stage trial net
  rw [add_assoc, sub_add_cancel]
  refine sum_cost V hw (subset₁.trans Finset.subset_union_left)
    (Finset.union_subset_union subset₂ e) hg ?_ ?_
  · intro i j k hi hj hk z
    exact v (kept.mp hj).1 (sub hk) (Finset.mem_union_left _ (kept.mp hi).1) (hg.rot z)
  · intro i j k hi hj hk z
    exact v (kept.mp hk).1 (sub hi) (Finset.mem_union_right _ (sub hj)) (hg.rot (hg.rot z))

end Shannon.Layer.Active.Return

/-!
## Expected contribution of returning flags

Compute the probabilities of joining the cut, returning and waiting.
Multiplying the first two by their respective prices gives the
one-step bound. The waiting flags can be tested again. The resulting
coefficient is `amount`.
-/

namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {β : Type} {G : Model β}
  {L : β → Flag E} {s m : Finset β} {w : β → ℝ} {V : Global cap} {d j n k : ℕ} {g : ℝ}

open Chain
open Chain.Twin
variable {l : ℝ}

lemma mass_two (w : β → ℝ) (L : β → Flag E) (s : Finset β)
    (P : Form E → Form E → Flag E → Prop) {p : ℝ}
    (hp : ∀ i ∈ s, 𝔼 a, 𝔼 b, ind (P a b (L i)) = p) :
    𝔼 a, 𝔼 b, ∑ i ∈ keep L s (P a b), w i = p * ∑ i ∈ s, w i := by
  simpa only [Fintype.expect_const] using
    mass_three w L s (fun a b (_ : Unit) => P a b)
      (fun i hi => by simp only [Fintype.expect_const]; exact hp i hi)

variable {X : Flag E}

lemma joins_prob (h : Dims (j + 1) X) :
    𝔼 a, 𝔼 b, ind (joins a b X) = (1 - dyad (j + 1)) * (1 + dyad (j + 2)) := by
  have eq (a b : Form E) : ind (joins a b X) =
      ind (hit a X.1) + ind (¬hit a X.2) * ind (hit b X.1) := by
    by_cases x : hit a X.1
    · simp [ind, joins, front, missed, x, x.mono h.1]
    by_cases t : hit a X.2 <;> simp [ind, joins, front, missed, t, x]
  simp_rw [eq, Finset.expect_add_distrib, Fintype.expect_const, ← Fintype.expect_mul_expect,
    prob_hit h.2.1, prob_miss h.2.2]
  unfold dyad
  ring

lemma fresh_prob (h : Dims (j + 1) X) :
    𝔼 a, 𝔼 b, ind (Fresh a b X) = (1 - dyad (j + 1)) * dyad (j + 2) := by
  have eq (a b : Form E) : ind (Fresh a b X) =
      (ind (¬hit a X.1) - ind (¬hit a X.2)) * ind (hit b X.1) := by
    by_cases x : hit a X.1
    · simp [ind, Fresh, x, x.mono h.1]
    by_cases t : hit a X.2 <;> simp [ind, Fresh, t, x]
  simp_rw [eq, ← Fintype.expect_mul_expect, Finset.expect_sub_distrib,
    prob_hit h.2.1, prob_miss h.2.2, prob_miss h.2.1]
  unfold dyad
  rw [pow_succ _ (j + 1)]
  ring

lemma wait_prob (h : Dims (j + 1) X) :
    𝔼 a, 𝔼 b, ind (pending a b X) = (dyad (j + 2)) ^ 2 := by
  have eq (a b : Form E) : ind (pending a b X) = ind (¬hit a X.2) * ind (¬hit b X.2) := by
    by_cases t : hit a X.2 <;> simp [ind, pending, missed, t]
  simp_rw [eq, ← Fintype.expect_mul_expect, prob_miss h.2.2]
  rw [sq]; rfl

def amount (j : ℕ) (g l : ℝ) :=
  let y := dyad (j + 2)
  (1 - dyad (j + 1)) * (g / (1 - y) + y * l)

lemma amount_nonneg (j : ℕ) (hg : 0 ≤ g) (hl : 0 ≤ l) : 0 ≤ amount j g l :=
  mul_nonneg (divisor j).le (add_nonneg (div_nonneg hg (divisor (j + 1)).le)
    (mul_nonneg (dyad_pos _).le hl))

lemma ready_prob (h : Module.finrank F X.1 = j) :
    𝔼 a, 𝔼 b, ind (ready a b X) = 1 - (dyad j) ^ 2 := by
  have eq (a b : Form E) : ind (ready a b X) =
      1 - ind (¬hit a X.1) * ind (¬hit b X.1) := by
    by_cases ha : hit a X.1 <;> by_cases hb : hit b X.1 <;> simp [ind, ready, front, ha, hb]
  simp_rw [eq, Finset.expect_sub_distrib, Fintype.expect_const,
    ← Fintype.expect_mul_expect, prob_miss h]
  rw [dyad, sq]

/-- The activation row may be applied after either cut. Only the first
successful cut is charged. -/
private lemma TestBound.recover
    (H : TestBound k j V (flagOne (E := E) d) (markOne d) g l) (hd : d ≤ 1)
    (h : Marked (j + 1) G L s m) (hm : ∀ i ∈ m, (L i).2 = (L i).1)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i) (hn : 1 < n) :
    amount j g l * (∑ i ∈ s, w i) + payout V j * (∑ i ∈ m, w i) ≤
      𝔼 A : Draw E (n + 1), trial V G w L s m (flagOne d) (markOne d) (read A) := by
  have e := mass_two w L s joins (fun _ hi => joins_prob (h.flags.dims hi))
  have v := mass_two w L s Fresh (fun _ hi => fresh_prob (h.flags.dims hi))
  have q := mass_two w L s pending (fun _ hi => wait_prob (h.flags.dims hi))
  have z := mass_two w L m ready (fun _ hi => ready_prob (h.dim hi))
  rw [first_row n (trial V G w L s m (flagOne d) (markOne d))]
  refine le_trans (b := den j * g / den (j + 1) * (𝔼 a, 𝔼 r, ∑ i ∈ keep L s (pending a r), w i) +
    (g * (𝔼 a, 𝔼 r, ∑ i ∈ keep L s (joins a r), w i) +
     l * (𝔼 a, 𝔼 r, ∑ i ∈ keep L s (Fresh a r), w i)) +
    markRate V j * ((1 - dyad j) * (𝔼 a, 𝔼 r, ∑ i ∈ keep L m (ready a r), w i)))
      ?_ ?_
  · rw [e, v, q, z, amount, payout]
    have t : 0 < 1 - dyad (j + 2) := divisor (j + 1)
    rw [show den j = 1 - dyad (j + 1) from rfl, show den (j + 1) = 1 - dyad (j + 2) from rfl]
    exact le_of_eq (by field_simp; ring)
  simp_rw [Finset.mul_expect, ← Finset.expect_add_distrib]
  apply mean_le
  intro a
  refine le_trans ?_ (Fintype.expect_const (ι := Form E) _).le
  apply mean_le
  intro r
  have b := start h (p k rfl).1 hm a r
  have u := mass_mean w (after a r L) (keep L m (ready a r))
    (fun A : Draw E n => markOne d (read A)) (p := 1 - dyad j)
    (fun _ hi => one_chance E j hd hn (b.base.dim hi))
  rw [← u, Finset.mul_expect]
  refine (add_le_add (add_le_add
    (H.wait (h.flags.sub (subset _ _ _)) (p.sub (subset _ _ _)) hw hn)
    (H.value b (charts h p a r) hw hn)) le_rfl).trans ?_
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  exact mean_le fun A => H.join (fun _ _ _ z t => hit.mono z t) h hm p hw a r (read A)

lemma TestBound.terminal
    (H : TestBound k j V (flagOne (E := E) d) (markOne d) g l) (hd : d ≤ 1) :
    Terminal k j V (flagOne (E := E) d) (markOne d) (amount j g l) (payout V j) := by
  intro β G L s m w n h p hw hn
  obtain _|n := n
  · omega
  let L' : β → Flag E := fun i => if i ∈ m then ((L i).1, (L i).1) else L i
  have hs (i) (hi : i ∈ s) : L' i = L i := ite_eq_right (h.dis hi)
  have hm (i) (hi : i ∈ m) : L' i = ((L i).1, (L i).1) := ite_eq_left hi
  have h' : Marked (j + 1) G L' s m := by
    refine ⟨⟨fun i hi => ?_, ?_⟩, h.dis, ?_, ?_⟩
    · rw [hs i hi]; exact h.flags.dims hi
    · intro i j k hi hj hk
      rw [hs i hi, hs j hj, hs k hk]
      exact h.flags.edges hi hj hk
    · intro i hi; rw [hm i hi]; exact h.dim hi
    · intro i j k hi hj hk e
      refine (h.pair hi hj hk e).imp_right ?_
      rintro ⟨sj, sk, eq, u⟩
      rw [hm i hi, hs j sj, hs k sk]
      exact ⟨sj, sk, eq, u⟩
  have y := H.recover hd h' (fun i hi => by rw [hm i hi]) (adjust p fun i hi => (hs i hi).symm)
    hw (by omega : 1 < n)
  rw [Finset.expect_sub_distrib, Fintype.expect_const, le_sub_iff_add_le]
  refine y.trans (mean_le fun A => cost_mono _ _ _ (Finset.union_subset_union ?_ ?_))
  · intro i hi
    obtain ⟨si, q⟩ := kept.mp hi
    rw [hs i si] at q
    exact kept.mpr ⟨si, q⟩
  · intro i hi
    obtain ⟨mi, q⟩ := kept.mp hi
    rw [hm i mi] at q
    exact kept.mpr ⟨mi, q⟩

def price (j : ℕ) (g l : ℝ) := (1 - dyad (j + 2)) * amount j g l

lemma TestBound.plan (H : TestBound k j V (flagOne (E := E) d) (markOne d) g l)
    (hd : d ≤ 1) (hg : 0 ≤ g) (hl : 0 ≤ l) :
    Plan k j V (flagOne (E := E) d) (markOne d) (price j g l) (payout V j) := by
  exact Twin.plan (H.terminal hd) (amount_nonneg j hg hl)

end Shannon.Layer.Active.Return
