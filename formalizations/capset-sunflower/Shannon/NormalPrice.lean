module

public import Shannon.NormalGeometry

@[expose] public section

/-!
# Projection bounds for binary flags through rank six

The increment assigned to a draw of the rows is uniform in the
attached set. Thus the flags missed by a row can be priced after
the successful cuts, even when those cuts use the same later rows.
-/

noncomputable section
namespace Shannon.Layer.Active.Normal
open Tensor Target Flags Projective
open scoped Classical BigOperators

variable {E D β : Type} [AddCommGroup E] [Module F E] [Finite E] [AddCommGroup D] [Module F D]
  [Fintype D] {G : Model β} {L : β → Flag E} {s t r : Finset β} {w : β → ℝ} {V : Global cap}
  {d : ℕ}

def Payment (V : Global cap) (G : Model β) (w : β → ℝ)
    (E D : Type) [AddCommGroup E] [Module F E] [Finite E]
    [AddCommGroup D] [Module F D] [Fintype D] (z : ℕ → ℝ) :=
  ∀ {d} {L : β → Flag E} {s}, System d G L s →
    ∃ k : (D →ₗ[F] Form E) → ℝ, z d * (∑ i ∈ s, w i) ≤ 𝔼 A, k A ∧
      ∀ A ⦃t⦄, Attached G L s t →
        cost V G w t + k A ≤ cost V G w (keep L s (flat A) ∪ t)

def evolve (z : ℕ → ℝ) (d : ℕ) :=
  (1 - 1 / 2 ^ d) * z (d - 1) + 1 / 2 ^ (d + 1) * z d

variable {z : ℕ → ℝ}

private lemma first (h : Payment V G w E D z) (f : System d G L s) (a : Form E) :
    ∃ k : (D →ₗ[F] Form E) → ℝ, z (d - 1) * (∑ i ∈ keep L s (front a), w i) ≤ 𝔼 A, k A ∧
      ∀ A ⦃t⦄, Attached G L s t →
        cost V G w t + k A ≤ cost V G w
          (keep (fun i => cut a (L i)) (keep L s (front a)) (flat A) ∪ t) := by
  obtain _|d := d
  · have e : keep L s (front a) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi, ha⟩ := kept.mp hi
      apply ha
      rw [Submodule.finrank_eq_zero.mp (f.dims hi).2.1]
      exact bot_le
    exact ⟨fun _ => 0, by simp [e],
      fun _ _ _ => by rw [add_zero]; exact cost_mono _ _ _ Finset.subset_union_right⟩
  have sub := subset L s (front a)
  obtain ⟨k, hk, p⟩ := h (f.after_cut a sub (fun _ hi => (kept.mp hi).2))
  exact ⟨k, hk, fun A _ e => p A ((e.sub sub).cut a)⟩

omit [Finite E] in
private lemma shrink (h : Attached G L s t) (p : r ⊆ t) : Attached G L s r :=
  ⟨h.dis.mono_right p, fun _ _ _ x y z e => h.pair x (p y)
    (Finset.union_subset_union Finset.Subset.rfl p z) e⟩

lemma payment_step (g : Symm G) (h : Payment V G w E D z) :
    Payment V G w E (F × D) (evolve z) := by
  intro d L s f
  choose k hk x using fun a => first h f a
  choose l hl y using fun a => h (f.sub (subset L s (missed a)))
  let charge (B : F × D →ₗ[F] Form E) :=
    let a := B (1, 0)
    let A := B.comp (LinearMap.inr F F D)
    k a A + l a A
  have eq (a : Form E) (A : D →ₗ[F] Form E) : charge (prepend a A) = k a A + l a A := by
    simp [charge, prepend]
  refine ⟨charge, ?_, ?_⟩
  · rw [average]
    simp_rw [eq, Finset.expect_add_distrib]
    have r := mean_le hk
    have t := mean_le hl
    rw [← Finset.mul_expect, mass_mean w L s front
      (fun _ hi => prob_hit (f.dims hi).2.1)] at r
    rw [← Finset.mul_expect, mass_mean w L s missed
      (fun _ hi => prob_miss (f.dims hi).2.2)] at t
    apply le_trans _ (add_le_add r t)
    unfold evolve
    exact le_of_eq (by ring)
  intro B t p
  let a := B (1, 0)
  let A := B.comp (LinearMap.inr F F D)
  have eb : B = prepend a A := by
    have r : B.comp (LinearMap.inl F F D) = LinearMap.id.smulRight a := by
      apply LinearMap.ext
      intro c
      change B (c, 0) = c • B (1, 0)
      rw [← map_smul]
      simp
    rw [prepend, ← r]
    exact (LinearMap.coprod_comp_inl_inr B).symm
  let u := keep (fun i => cut a (L i)) (keep L s (front a)) (flat A)
  have q : Attached G L (keep L s (missed a)) (u ∪ t) :=
    shrink (p.tail f g a) (Finset.union_subset_union_left (subset _ _ _))
  rw [eb, eq, ← add_assoc]
  refine (add_le_add (x a A p) le_rfl).trans ((y a A q).trans (cost_mono _ _ _ ?_))
  intro i hi
  rcases Finset.mem_union.mp hi with m | m
  · obtain ⟨r, v⟩ := kept.mp m
    obtain ⟨si, m⟩ := kept.mp r
    exact Finset.mem_union_left _ (kept.mpr ⟨si, flat_missed m (f.dims si).1 v⟩)
  rcases Finset.mem_union.mp m with m | m
  · obtain ⟨r, v⟩ := kept.mp m
    obtain ⟨si, m⟩ := kept.mp r
    exact Finset.mem_union_left _ (kept.mpr ⟨si, flat_front m (f.dims si).1 v⟩)
  exact Finset.mem_union_right _ m

def Charge (V : Global cap) (G : Model β) (w : β → ℝ) (E : Type)
    [AddCommGroup E] [Module F E] [Finite E] (d : ℕ) (c : ℝ) :=
  ∀ ⦃L : β → Flag E⦄ ⦃s t⦄, System d G L s → Attached G L s t →
    cost V G w t + c * (∑ i ∈ s, w i) ≤ cost V G w (s ∪ t)

lemma empty (h : ∀ d, Charge V G w E d (z d)) :
    Payment V G w E (Fin 0 → F) z := by
  intro d L s f
  refine ⟨fun _ => z d * ∑ i ∈ s, w i, by simp, ?_⟩
  intro A t p
  refine (h d f p).trans (cost_mono _ _ _ (Finset.union_subset_union_left ?_))
  intro i hi
  refine kept.mpr ⟨hi, fun u _ => ?_⟩
  rw [Subsingleton.elim u 0, map_zero]
  exact fun e => e (by simp)

end Shannon.Layer.Active.Normal

/-!
## Combining full and flat projections

Full projections are priced through the nonzero binary points. Their
common expected fiber weight is bounded before the point price is
applied. The ordered split then preserves the entire flat payment.
-/

namespace Shannon.Layer.Active.Normal
open Tensor Target Flags Projective
open scoped Classical BigOperators

variable {E D β : Type} [AddCommGroup E] [Module F E] [Finite E] [AddCommGroup D] [Module F D]
  [Fintype D] {G : Model β} {L : β → Flag E} {s : Finset β} {w : β → ℝ} {V : Global cap} {d : ℕ}

lemma grouped (V : Global cap) (hw : ∀ i, 0 ≤ w i) (f : System d G L s)
    (A : D →ₗ[F] Form E) :
    (block (point D) (nz D)).price V
      (fun p => ∑ i ∈ keep L s (label A p.val), w i) ≤
      cost V G w (keep L s (fun X => full A X.2)) := by
  have hn (p : nz D) := (in_nz D).mp p.property
  apply quotient V G w _ _ (fun p => keep L s (label A p.val)) _ hw
  · intro p i hi
    exact kept.mpr ⟨(kept.mp hi).1, (kept.mp hi).2.1⟩
  · intro p q u i j k hi hj hk h
    obtain ⟨si, x⟩ := kept.mp hi
    obtain ⟨sj, y⟩ := kept.mp hj
    obtain ⟨sk, z⟩ := kept.mp hk
    change (p.val = q.val ∧ q.val = u.val) ∨ p.val + q.val + u.val = 0
    rcases f.edges si sj sk h with ⟨rfl, rfl⟩ | e | e
    · exact .inl ⟨unique (f.dims si) (hn p) (hn q) x y, unique (f.dims sj) (hn q) (hn u) y z⟩
    · exact .inr (triangle e (f.dims si) (f.dims sj) (f.dims sk) x y z (hn p) (hn q) (hn u))
    right
    rw [add_right_comm]
    exact triangle e (f.dims si) (f.dims sk) (f.dims sj) x z y (hn p) (hn u) (hn q)
  intro p
  refine (f.sub (subset _ _ _)).free V hw ?_
  intro i j k hi hj hk e
  exact different e (kept.mp hi).2 (kept.mp hj).2 (kept.mp hk).2 (hn p) (hn p) rfl

lemma point_mean (V : Global cap) (hw : ∀ i, 0 ≤ w i) (f : System d G L s)
    (h : Success E D d) :
    (1 / 2 ^ (d + 1) * volume d) * (∑ i ∈ s, w i) * points V (F × D) ≤
      𝔼 A : F × D →ₗ[F] Form E, cost V G w (keep L s (fun X => full A X.2)) := by
  let M := block (point (F × D)) (nz (F × D))
  let W (A : F × D →ₗ[F] Form E) (p : nz (F × D)) :=
    ∑ i ∈ keep L s (label A p.val), w i
  let _ : Nonempty (nz (F × D)) := ⟨⟨(1, 0), (in_nz _).mpr (by simp)⟩⟩
  have hw' (A p) : 0 ≤ W A p := Finset.sum_nonneg fun _ _ => hw _
  have hp := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ (d + 1)) (volume_pos d).le)
    (Finset.sum_nonneg (s := s) fun i _ => hw i)
  unfold points Projective.value cost
  rw [← Model.scale _ _ _ hp]
  refine le_trans ?_ ((price_mean V M W hw').trans (mean_le fun A => grouped V hw f A))
  refine M.mono V (fun p => mean_nonneg _ (fun _ => hw' _ _)) ?_
  intro p
  simp only [W, keep, Finset.sum_filter, Finset.expect_sum_comm, mul_one, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  refine (mul_le_mul_of_nonneg_right
    (chance h (f.dims hi) ((in_nz _).mp p.property)) (hw i)).trans ?_
  rw [Finset.expect_mul]
  exact le_of_eq (mean_eq fun A => by simp [ind])

def run : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, z => z
  | n + 1, z => evolve (run n z)

variable {z : ℕ → ℝ}

private structure Sample (V : Global cap) (G : Model β) (w : β → ℝ)
    (E : Type) [AddCommGroup E] [Module F E] [Finite E] (d : ℕ) (z : ℕ → ℝ) where
  D : Type
  [group : AddCommGroup D]
  [module : Module F D]
  [finite : Fintype D]
  card : Fintype.card D = 2 ^ d
  ok : Success E D d
  pay : Payment V G w E D (run d z)
  lower : pt V d ≤ points V (F × D)

attribute [local instance] Sample.group Sample.module Sample.finite

private def sample (g : Symm G) (h : ∀ d, Charge V G w E d (z d)) :
    (d : ℕ) → Sample V G w E d z
  | 0 => by
    let Z := Fin 0 → F
    have c : Fintype.card Z = 1 := Fintype.card_unique
    refine ⟨Z, c, ?_, empty h, ?_⟩
    · intro U _
      have a (A : Z →ₗ[F] Form E) : full A U :=
        fun p hp => (hp (Subsingleton.elim p 0)).elim
      simp [volume, ind, a]
    refine le_trans ?_ (point_step V Z)
    rw [c, Nat.cast_one, pt]
    exact ordered.lower V ![1, points V Z] 0
  | d + 1 => by
    let j := sample g h d
    have c : Fintype.card (F × j.D) = 2 ^ (d + 1) := by
      rw [Fintype.card_prod, j.card, show Fintype.card F = 2 from ZMod.card 2,
        pow_succ, Nat.mul_comm]
    refine ⟨F × j.D, c, step j.ok, payment_step g j.pay, ?_⟩
    exact Projective.extend V c j.lower

def improved (V : Global cap) (z : ℕ → ℝ) (d : ℕ) :=
  run (d + 1) z d + slope V * (1 / 2 ^ (d + 1) * volume d) * pt V d

theorem project (g : Symm G) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ d, Charge V G w E d (z d)) (d : ℕ) :
    Charge V G w E d (improved V z d) := by
  intro L s t f u
  let j := sample g h d
  have c : Fintype.card (F × j.D) = 2 ^ (d + 1) := by
    rw [Fintype.card_prod, j.card, show Fintype.card F = 2 from ZMod.card 2, pow_succ, Nat.mul_comm]
  obtain ⟨k, hk, b⟩ := payment_step g j.pay f
  have pay (A : F × j.D →ₗ[F] Form E) :
      cost V G w t + k A + slope V * cost V G w (keep L s (fun X => full A X.2)) ≤
        cost V G w (s ∪ t) := by
    have o := ordered_cost V hw ((subset _ _ _).trans Finset.subset_union_left)
      (Finset.union_subset_union_left (subset _ _ _)) g (apart c g u f A)
    have a := ((endpointLaws V).sun_estimate _ _ (cost_nonneg _ _ _ _)
      (cost_nonneg _ _ _ _)).trans o
    exact (add_le_add (b A u) le_rfl).trans a
  have v := mean_le pay
  simp only [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at v
  have hp := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ (d + 1)) (volume_pos d).le)
    (Finset.sum_nonneg (s := s) fun i _ => hw i)
  have a := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left j.lower hp).trans
    (point_mean V hw f j.ok)) (slope_nonneg V)
  refine le_trans ?_ ((add_le_add (add_le_add le_rfl hk) a).trans v)
  rw [improved, run]
  exact le_of_eq (by ring)

end Shannon.Layer.Active.Normal

/-!
## The six rank bounds

At stage n the table contains the improved bounds through rank n + 1.
For the next projection we use these bounds at lower ranks and the plane
estimate at rank n + 2. The certificate uses the entry at rank six.
-/

namespace Shannon.Layer.Active
open Tensor Target Flags Projective Filter
open scoped Classical

namespace Normal

variable {E β : Type} [AddCommGroup E] [Module F E] [Finite E]
  {G : Model β} {w : β → ℝ}

/-- The two-row projection in rank one. Either both rows miss the
upper, with probability 1/16, or the new bound is independent of the
old rank-one price. Summing the retries gives the factor 1/10. -/
def planeRate (V : Global cap) := slope V * (3 + pt V 1) / 10

private lemma planes (V : Global cap) (g : Symm G) (hw : ∀ i, 0 ≤ w i) :
    Charge V G w E 1 (planeRate V / den 1) := by
  let r := planeRate V / den 1
  have iter (n : ℕ) : Charge V G w E 1 (r * (1 - (1 / 16) ^ n)) := by
    induction n with
    | zero =>
      intro L s t _ _
      simpa using cost_mono V G w (Finset.subset_union_right (s₁ := s) (s₂ := t))
    | succ n ih =>
      let z := fun i => if i = 1 then r * (1 - (1 / 16) ^ n) else slope V / 2 / den i
      have ok : ∀ i, Charge V G w E i (z i) := by
        intro i
        unfold z
        split
        · subst i; exact ih
        · exact fun _ _ _ f h => h.charge V g hw f
      convert project g hw ok 1 using 1
      norm_num [improved, run, evolve, volume, z, r, planeRate, den, pow_succ]
      ring
  intro L s t f h
  have e := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num)
  have v := ((e.const_sub 1).const_mul r).mul_const (∑ i ∈ s, w i)
  simpa using le_of_tendsto' (v.const_add (cost V G w t)) (fun n => iter n f h)

/-- Start with the plane bound at every positive rank. Each step replaces
one entry by the bound obtained by projecting from all lower ranks. -/
def table (V : Global cap) : ℕ → ℕ → ℝ
  | 0, 0 => slope V / 2 / den 0
  | 0, d + 1 => planeRate V / den (d + 1)
  | n + 1, i => if i = n + 2 then improved V (table V n) i else table V n i

private lemma table_ok (V : Global cap) (g : Symm G) (hw : ∀ i, 0 ≤ w i) (n : ℕ) :
    ∀ i, Charge V G w E i (table V n i) := by
  induction n with
  | zero =>
    rintro (_ | i) L s t f h
    · exact h.charge V g hw f
    · exact h.lift_charge V g (k := 1) (fun _ _ _ a b => planes V g hw a b) (by omega) f
  | succ n ih =>
    intro i
    rw [table]
    split
    · exact project g hw ih _
    · exact ih i

/-- Coefficients of twice the rank-six factor, in order of increasing rank.
The first two terms multiply 1 and the three-point price. Storing numerator
and denominator separately lets the integer checker use the same table. -/
def coeff : Fin 7 → ℕ × ℕ
  | 0 => (35746415513830415161530074108684578853301, 54445178707350154154139937189082913832960)
  | 1 => (2762216367387501263562200786204226334009, 108890357414700308308279874378165827665920)
  | 2 => (8924939505096507855050275084217387445, 21778071482940061661655974875633165533184)
  | 3 => (17022483923829624895214029821435, 10633823966279326983230456482242756608)
  | 4 => (28638441055972771561125, 20282409603651670423947251286016)
  | 5 => (9922480155, 37778931862957161709568)
  | 6 => (78129765, 17179869184)

def weight (i : Fin 7) : ℝ := (coeff i).1 / (coeff i).2

def factor (V : Global cap) : ℝ :=
  (weight 0 + pt V 1 * weight 1 + pt V 2 * weight 2 + pt V 3 * weight 3 +
    pt V 4 * weight 4 + pt V 5 * weight 5 + pt V 6 * weight 6) / 2

theorem six (V : Global cap) (g : Symm G) (hw : ∀ i, 0 ≤ w i) :
    Charge V G w E 6 (slope V * factor V / den 6) := by
  convert table_ok (E := E) V g hw 5 6 using 1
  have step (n i : ℕ) : table V (n + 1) i =
      if i = n + 2 then improved V (table V n) i else table V n i := by rw [table]
  -- Collect like terms before expanding the next row of the table.
  norm_num [step 4, improved, run, evolve, volume, den]
  ring_nf
  norm_num [step 3, improved, run, evolve, volume, den]
  ring_nf
  norm_num [step 2, improved, run, evolve, volume, den]
  ring_nf
  norm_num [step 1, improved, run, evolve, volume, den]
  ring_nf
  norm_num [table, improved, run, evolve, volume, den, factor, weight, coeff, planeRate]
  ring

lemma factor_pos (V : Global cap) : 0 ≤ factor V := by
  have hg := (pt_bounds V 1).1
  have a := (pt_bounds V 2).1
  have b := (pt_bounds V 3).1
  have c := (pt_bounds V 4).1
  have d := (pt_bounds V 5).1
  have e := (pt_bounds V 6).1
  norm_num [factor, weight, coeff]
  positivity

end Normal

def normalRate (V : Global cap) := slope V * Normal.factor V

lemma normalRate_nonneg (V : Global cap) : 0 ≤ normalRate V :=
  mul_nonneg (slope_nonneg V) (Normal.factor_pos V)

theorem Attached.normal_charge {E β : Type} [AddCommGroup E] [Module F E] [Finite E]
    {G : Model β} {w : β → ℝ} {L : β → Flag E} {s t : Finset β} {d : ℕ}
    (V : Global cap) (g : Symm G) (hw : ∀ i, 0 ≤ w i) (hd : 6 ≤ d)
    (f : System d G L s) (h : Attached G L s t) :
    cost V G w t + normalRate V / den d * (∑ i ∈ s, w i) ≤ cost V G w (s ∪ t) :=
  h.lift_charge V g (fun _ _ _ x y => Normal.six V g hw x y) hd f

end Shannon.Layer.Active
