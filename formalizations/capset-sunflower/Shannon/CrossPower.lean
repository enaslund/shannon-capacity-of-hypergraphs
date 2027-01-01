module

public import Shannon.CrossFiber
public import Shannon.TritLine

@[expose] public section

/-!
# Averaging the two-exception estimate

First fix the residue. For each word, average the two coordinates
of the offer in `CrossFiber` over the random rows. Then combine
the residues with the ternary quotient. For constant weights the
single exceptions contribute a linear term, and pairs contribute
the quadratic term with coefficient n(n + 1)/2.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Cross
open Tensor Target Flags Axial
open scoped Classical BigOperators

open Twin
variable {ι : Type} [Fintype ι] [DecidableEq ι]
attribute [local instance high] choiceEq
variable {V : Global cap} {n r : ℕ}

variable (u : Axial.Contact V) {η κ : ℝ} {D R : ℕ → ℝ} {w : Word ι → ℝ}

section
variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {X : Flag E}

private lemma last_two {d : ℕ} (h : d ≤ Module.finrank F X.1) (hn : 1 < n) :
    (𝔼 A : Draw E n, ind (shadow 0 (read A) X)) ≤ 2 * (1 / 2 ^ d) - (1 / 2 ^ d) ^ 2 := by
  let f (a : Form E) := ind (¬hit a X.1)
  have p : (𝔼 a, f a) ≤ 1 / 2 ^ d := by
    unfold f
    rw [prob_miss (rfl : Module.finrank F X.1 = _)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  have e (a b : Form E) : ind (¬hit a X.1 ∨ ¬hit b X.1) =
      f a + f b - f a * f b := by
    by_cases i : hit a X.1 <;> by_cases j : hit b X.1 <;> norm_num [f, ind, i, j]
  simp only [shadow]
  rw [mean_two hn (fun a b => ind (¬hit a X.1 ∨ ¬hit b X.1))]
  simp only [e, Finset.expect_sub_distrib, Finset.expect_add_distrib, Fintype.expect_const,
    ← Finset.mul_expect, ← Finset.expect_mul]
  have l : 1 / (2 : ℝ) ^ d ≤ 1 := (div_le_iff₀ (by positivity)).mpr
    (by simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := d))
  linarith only [sq_nonneg ((𝔼 a, f a) - 1 / 2 ^ d),
    mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr p)]

/-- One prefix row is always available. If it misses a seven-dimensional space,
both final tests still see seven dimensions instead of six. -/
lemma shadow.both (h : 7 + r ≤ Module.finrank F X.1) (hn : r + 2 < n) :
    (𝔼 A : Draw E n, ind (shadow (r + 1) (read A) X)) ≤ 64771 / 2097152 := by
  induction r generalizing X n with
  | zero =>
    obtain _|n := n
    · omega
    rcases (show 7 ≤ Module.finrank F X.1 from h).eq_or_lt with e | e
    · rw [first_row n (fun A => ind (shadow 1 A X))]
      refine (mean_le (g := fun a : Form E =>
        127 / 4096 - ind (¬hit a X.1) * (127 / 4096 - 255 / 16384)) ?_).trans ?_
      · intro a
        by_cases p : hit a X.1
        · have v := last_two (X := cut a X) (d := 6) (rank_cut p e.symm).ge
            (by omega : 1 < n)
          norm_num [ind, p] at v ⊢
          exact v
        have v := last_two (X := cut a X) (d := 7)
          (by change 7 ≤ Module.finrank F (X.1 ⊓ a.ker : Space E)
              rw [inf_eq_left.mpr (miss p), e]) (by omega : 1 < n)
        norm_num [ind, p] at v ⊢
        exact v
      rw [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.expect_mul, prob_miss e.symm]
      norm_num
    rw [first_row n (fun A => ind (shadow 1 A X)),
      ← Fintype.expect_const (ι := Form E) (64771 / 2097152 : ℝ)]
    apply mean_le
    intro a
    exact (last_two (X := cut a X) (d := 7) (rank_cut_ge a e) (by omega : 1 < n)).trans
      (by norm_num)
  | succ r ih =>
    obtain _|n := n
    · omega
    rw [first_row n (fun A => ind (shadow (r + 2) A X)),
      ← Fintype.expect_const (ι := Form E) (64771 / 2097152 : ℝ)]
    apply mean_le
    intro a
    exact ih (X := cut a X) (rank_cut_ge a h) (by omega : r + 2 < n)

end

def base := 2032381 / 2097152 + u.y * (64771 / 2097152)
def extra (η κ : ℝ) := κ * η * u.y * (961 / 65536)

lemma saved (hw : ∀ i, 0 ≤ w i) (a : Fin 3) (hn : Fintype.card ι + 6 ≤ n) :
    base u * (∑ i ∈ byRes binary a, w i) ≤
      𝔼 A : Draw (Ambient ι 4) n, ∑ i ∈ byRes binary a, binaryPay u w (read A) i := by
  rw [Finset.expect_sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have e := shadow.both (X := chart 4 i) (r := (ones i).card)
    (by rw [chart_rank])
    (show (ones i).card + 2 < n by have := (down i).isLt; unfold down at this; dsimp at this; omega)
  simp only [binaryPay, down, Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect]
  have f := mul_le_mul_of_nonneg_left e (mul_nonneg (sub_nonneg.mpr u.y_le) (hw i))
  unfold base
  norm_num at f
  linarith only [f]

lemma received (hw : ∀ i, 0 ≤ w i) (a : Fin 3) (hn : Fintype.card ι + 6 ≤ n) :
    961 / 65536 * (∑ i ∈ byRes twice a, w i) ≤
      𝔼 A : Draw (Ambient ι 4) n, ∑ i ∈ byRes twice a, extraPay w (read A) i := by
  rw [Finset.expect_sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have p : twice i := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have e := firm.prob (X := chart 4 i) (r := rank i) (nested _ _)
    (by rw [chart_rank, rank]; omega) (up_rank p 4)
    (show rank i + 1 < n by unfold rank; have := Finset.card_le_univ (ones i); omega)
  simp only [extraPay, ← Finset.mul_expect]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left e (hw i)

def targets (η κ : ℝ) (D R : ℕ → ℝ) (w : Word ι → ℝ) (a : Fin 3) : Fin 2 → ℝ :=
  ![(∑ i ∈ byRes single a, earned V D R (boost u) w i) * u.x +
      marksRate V * (∑ i ∈ byRes binary a, w i) * u.x,
    base u * (∑ i ∈ byRes binary a, w i) + extra u η κ * (∑ i ∈ byRes twice a, w i)]

lemma targets_pos (H : ∀ k, Inputs (Ambient ι 4) V k (D k) (R k))
    (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hw : ∀ i, 0 ≤ w i) (a : Fin 3) (i : Fin 2) :
    0 ≤ targets u η κ D R w a i := by
  fin_cases i
  · have hx := u.xp
    have hp := Twin.marks_nonneg V
    have po (x : Word ι) : 0 ≤ earned V D R (boost u) w x := by
      exact mul_nonneg (ordinary_pos H (boost_pos u) _) (hw _)
    exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun x _ => po x) hx.le)
      (mul_nonneg (mul_nonneg hp (Finset.sum_nonneg fun x _ => hw x)) hx.le)
  have h := u.yp
  exact add_nonneg (mul_nonneg (by unfold base; positivity)
    (Finset.sum_nonneg fun x _ => hw x)) (mul_nonneg (by unfold extra; positivity)
      (Finset.sum_nonneg fun x _ => hw x))

lemma residue (H : ∀ k, Inputs (Ambient ι 4) V k (D k) (R k))
    (hη : 0 ≤ η) (B : RankBound V η) (hκ : 0 ≤ κ) (K : Factor V κ)
    (hw : ∀ i, 0 ≤ w i) (a : Fin 3) :
    ordered.price V (targets u η κ D R w a) ≤
      cost V (words ι) w (Finset.univ.filter fun x => res x = a) := by
  let n := Fintype.card ι + 6
  let f (A : Draw (Ambient ι 4) n) := offer u η κ w a (read A)
  have p : ∀ i, targets u η κ D R w a i ≤ 𝔼 A, f A i := by
    intro i
    fin_cases i
    · change (∑ i ∈ byRes single a, earned V D R (boost u) w i) * u.x +
          marksRate V * (∑ i ∈ byRes binary a, w i) * u.x ≤
        𝔼 A : Draw (Ambient ι 4) n, doubled u w a (read A)
      let v (x) := u.x * w x
      have low : ∑ i ∈ byRes single a, earned V D R (boost u) v i +
          marksRate V * (∑ i ∈ byRes binary a, v i) ≤
          𝔼 A : Draw (Ambient ι 4) n, ∑ l : Slot ι,
            Twin.reward V (shield u w (read A)) a (read A) l.val := by
        rw [← flags_mass, ← marks_mass, Finset.mul_sum, ← Finset.sum_add_distrib,
          Finset.expect_sum_comm]
        exact Finset.sum_le_sum fun l _ =>
          (Twin.flag_term (boost_pos u) H (fun i => mul_nonneg u.xp.le (hw i))
            (by unfold n; omega)).trans (reward_safe u hw le_rfl)
      refine le_trans ?_ (low.trans (mean_le fun _ => doubled_bound u hw))
      simp only [Twin.earned, v, mul_comm u.x, ← mul_assoc, ← Finset.sum_mul, le_refl]
    change base u * (∑ i ∈ byRes binary a, w i) + extra u η κ * (∑ i ∈ byRes twice a, w i) ≤
        𝔼 A : Draw (Ambient ι 4) n, sumPay u η κ w a (read A)
    simp only [sumPay, Finset.expect_add_distrib, ← Finset.mul_expect,
      extra, mul_assoc (κ * η * u.y)]
    exact add_le_add (saved u hw a le_rfl) (mul_le_mul_of_nonneg_left (received hw a le_rfl)
      (mul_nonneg (mul_nonneg hκ hη) u.yp.le))
  have hf (A i) : 0 ≤ f A i := offer_pos u hη hκ hw _
  refine (ordered.mono V (fun i => mean_nonneg _ fun A => hf A i) p).trans ?_
  exact (price_mean V ordered f hf).trans
    ((mean_le fun A => offer_price u hη B hκ K hw a (read A)).trans (Fintype.expect_const _).le)

theorem total (H : ∀ k, Inputs (Ambient ι 4) V k (D k) (R k))
    (hη : 0 ≤ η) (B : RankBound V η) (hκ : 0 ≤ κ) (K : Factor V κ) (hw : ∀ i, 0 ≤ w i) :
    capacity C3 / 3 * S V
      ((∑ i ∈ Finset.univ.filter single, earned V D R (boost u) w i) * u.x +
        marksRate V * (∑ i ∈ Finset.univ.filter binary, w i) * u.x)
      (base u * (∑ i ∈ Finset.univ.filter binary, w i) +
        extra u η κ * (∑ i ∈ Finset.univ.filter twice, w i)) ≤
    (words ι).price V w := by
  let f := targets u η κ D R w
  let v (a : Fin 3) := ordered.price V (f a)
  have c : 0 ≤ capacity C3 / 3 :=
    div_nonneg (zero_le_one.trans (one_le_capacity C3_diag)) (by norm_num)
  have hs := price_sum V ordered Finset.univ f (targets_pos u H hη hκ hw)
  have eq : (fun i => ∑ a, f a i) =
      ![(∑ i ∈ Finset.univ.filter single, earned V D R (boost u) w i) * u.x +
          marksRate V * (∑ i ∈ Finset.univ.filter binary, w i) * u.x,
        base u * (∑ i ∈ Finset.univ.filter binary, w i) +
          extra u η κ * (∑ i ∈ Finset.univ.filter twice, w i)] := by
    funext i
    fin_cases i <;> simp [f, targets, byRes, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_fiberwise]
  rw [eq] at hs
  refine (mul_le_mul_of_nonneg_left hs c).trans ((average V v
    (fun _ => ordered.nonneg V _)).trans ?_)
  rw [← cost_univ V (words ι) w]
  refine quotient V _ _ ternary _ (fun a => Finset.univ.filter fun x => res x = a) v hw
    (fun _ => Finset.subset_univ _) ?_ (residue u H hη B hκ K hw)
  intro i k l x y z hx hy hz e
  rw [← (Finset.mem_filter.mp hx).2, ← (Finset.mem_filter.mp hy).2, ← (Finset.mem_filter.mp hz).2]
  exact residue_line e

theorem constant (H : ∀ k, Inputs (Ambient (Fin (n + 1)) 4) V k (D k) (R k))
    (hη : 0 ≤ η) (B : RankBound V η) (hκ : 0 ≤ κ) (hp : Factor V κ) {t : ℝ} (ht : 0 ≤ t) :
    capacity C3 / 3 * S V
      (bin n (Twin.ordinary V D R (boost u)) * ((n + 1 : ℕ) * t) * u.x + marksRate V * u.x)
      (base u + extra u η κ * (n * (n + 1 : ℝ) / 2 * t ^ 2)) ≤ K V (1 / 2) (1 / 2) t ^ (n + 1) := by
  let ρ := fun _ : Fin (n + 1) => t
  have hw (x) : 0 ≤ mass ρ x := Finset.prod_nonneg fun i _ => digit_nonneg ht _
  have p := total u H hη B hκ hp hw
  have e : ∑ x ∈ Finset.univ.filter single, earned V D R (boost u) (mass ρ) x =
      piece ρ single (Twin.ordinary V D R (boost u)) := by
    exact Finset.sum_congr rfl fun x hx => by rw [Twin.earned, size_eq (Finset.mem_filter.mp hx).2]
  rw [e, tip_mass, binary_sum, mul_one, mul_one, twice_mass] at p
  have m := p.trans (Layer.product V _ ρ (fun _ => ht))
  simpa only [ρ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.prod_const] using m

end Shannon.Layer.Active.Chain.Cross

/-!
## A homogeneous estimate for two exceptional letters

The estimate `Cross.constant` assigns weight 1/2 to the two
ordinary letters and weight t to the exceptional one. Balance
the ordinary weights a and b, set t = c/(a + b), and scale back.
The result in `extended` has degree n + 1 in (a, b, c).
-/

namespace Shannon.Axial.Wave.Two
open Tensor Target Layer Layer.Active Chain.Twin

variable {V : Global cap} {q : ℝ}

open Chain

theorem factor {u : Contact V} (hu : u.p = 0.82) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hp : PointBound V q) (hΓ : capacity C3 ≤ 9 / 4) :
    Cross.Factor V (slope (retained (rate V) (score V q) u.v)) := by
  intro a b c ha hb hc
  rcases hc.eq_or_lt with h | h
  · have hw (i) : 0 ≤ ![a, b, c] i := by fin_cases i <;> assumption
    have e : (independent (Fin 2)).price V ![a, b] ≤ K V a b c :=
      Tags.map_price V hw Fin.castSucc (by intro i; fin_cases i <;> exact le_rfl) (by
        intro i j k _ _ _
        exact (show ∀ i j k : Fin 2, C3 i.castSucc j.castSucc k.castSucc → i = j ∧ j = k by
          unfold C3; decide) i j k)
    rw [independent_price _ _ (by intro i; fin_cases i <;> assumption)] at e
    simpa [Fin.sum_univ_two, ← h] using e
  rcases (add_nonneg ha hb).eq_or_lt with e | e
  · have t : u.v ≤ 6 := (div_le_iff₀ u.yp).mpr (by linarith [u.py, u.x_le])
    have r : retained (rate V) (score V q) u.v ≤ 1 / 2 := by
      unfold retained
      linarith [rate_le V, (score_bounds V hq hq').2]
    have l : slope (retained (rate V) (score V q) u.v) ≤ 1 := by
      unfold slope
      exact (div_le_iff₀ (by norm_num)).mpr
        ((mul_le_mul hΓ r (retained_pos u hq hq').le (by norm_num)).trans (by norm_num))
    rw [← e, zero_add]
    exact (mul_le_of_le_one_left hc l).trans (ternary.lower V ![a, b, c] 2)
  simpa using tilted 0 hu hq hq' hp ha hb e h

/-- A uniform lower bound allows either test to use an idle row. -/
theorem extended {u : Contact V} (hu : u.p = 0.82) (w : Contact V)
    (lo : 0 ≤ q) (hi : q ≤ 1) (hΓ : capacity C3 ≤ 9 / 4)
    (hq : PointBound V q)
    (n : ℕ) (hn : 0 < n) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (hc : 0 < c) :
    let e := retained (rate V) (score V q) u.v
    (a + b) ^ (n - 1) * (capacity C3 / 3 * S V
      ((ordinaryGain V w.x q n * ((n + 1 : ℕ) * c) +
        markPart V * (a + b) * w.x) * (a + b))
      (Cross.base w * (a + b) ^ 2 + Cross.extra w e (slope e) * (n * (n + 1 : ℝ) / 2 * c ^ 2))) ≤
      K V a b c ^ (n + 1) := by
  intro η
  have he : 0 < η := retained_pos u lo hi
  have hg : 0 < capacity C3 := zero_lt_one.trans_le (one_le_capacity C3_diag)
  have hs : 0 < slope η := by unfold slope; positivity
  have e : K V ((a + b) / 2) ((a + b) / 2) c = (a + b) * K V (1 / 2) (1 / 2) (c / (a + b)) := by
    rw [← Trit.scale V hab.le, mul_one_div, mul_div_cancel₀ _ hab.ne']
  let I := Chain.Axes (Fin (n + 1)) 4
  let D := base V q
  let R := dual V q
  have H (k : ℕ) : Inputs (I → Flags.F) V k (D k) (R k) :=
    with_returns k (leafRate_pos V lo hi) (leafPrice hΓ lo hi hq)

  have p := Cross.constant w H he.le (rank_bound hu lo hi hq) hs.le
    (factor hu lo hi hq hΓ) (div_pos hc hab).le
  have marks : marksRate V = markPart V := by
    norm_num [marksRate, markPart, payout, Chain.dyad, markRate, centerRate]
    ring
  rw [marks] at p
  have bound := mul_le_mul_of_nonneg_left p (pow_nonneg hab.le (n + 1))
  rw [← mul_pow, ← e] at bound
  refine le_trans ?_ (bound.trans (pow_le_pow_left₀ (ternary.nonneg V _) (K_balance V ha hb hc.le) _))
  -- Bring the common factor (a + b)² inside the ordered valuation.
  rw [show (a + b) ^ (n + 1) = (a + b) ^ (n - 1) * (a + b) ^ 2 by
    rw [← pow_add, show n - 1 + 2 = n + 1 by omega], mul_assoc ((a + b) ^ (n - 1))]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hab.le _)
  rw [mul_left_comm ((a + b) ^ 2), ← Wave.scale V (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hp : 0 ≤ bin n (ordinary V D R (boost w)) :=
    (bin.const n 0).symm.le.trans (bin.mono _ fun i _ => ordinary_pos H (boost_pos w) i)
  have hm : 0 ≤ markPart V := marks ▸ marks_nonneg V
  have hy := w.yp
  have hx := w.xp
  apply ordered.mono V
  · intro i
    fin_cases i <;> simp [Cross.base, Cross.extra]
      <;> positivity
  intro i
  fin_cases i <;> simp
  · have f := mul_le_mul_of_nonneg_right (lower_gain w hΓ q n)
      (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) * c)
    refine (mul_le_mul_of_nonneg_right
      (add_le_add f le_rfl) hab.le).trans_eq ?_
    field_simp
    unfold D R
    ac_rfl
  · apply le_of_eq
    field_simp

end Shannon.Axial.Wave.Two
