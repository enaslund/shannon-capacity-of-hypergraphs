module

public import Corners.Grid
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-! # Fixing a prime before sending the dimension to infinity -/

public section
noncomputable section
namespace Corners
open MeasureTheory Filter Topology

/-- A linear loss on every tensor power does not affect the rate. -/
theorem drop_linear {x y A : ℝ} (hy : 0 ≤ y)
    (h : ∀ k : ℕ, 0 < k → x^k ≤ (1+k*A)*y^k) : x ≤ y := by
  by_contra! he
  have hx := hy.trans_lt he
  rcases hy.eq_or_lt with h0|hy
  · subst y
    simpa using (not_le.mpr hx) (by simpa using h 1 one_pos)
  have hg := (one_lt_div hy).mpr he
  have t := (tendsto_pow_const_div_const_pow_of_one_lt 0 hg).add
    ((tendsto_pow_const_div_const_pow_of_one_lt 1 hg).mul_const A)
  obtain ⟨k,hk,h'⟩ := ((eventually_gt_atTop 0).and
    (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) + 0*A < 1)))).exists
  have h'' : (1+k*A) / (x/y)^k < 1 := by
    simpa only [add_div,mul_div_right_comm,pow_zero,pow_one] using h'
  rw [div_lt_one (by positivity), div_pow, lt_div_iff₀ (by positivity)] at h''
  exact (h k hk).not_gt h''

variable {d q p : ℕ} {S : Block d}

theorem Steps.bound [NeZero p] (hs : Steps q S) (hd : 0 < d)
    (hS : MeasurableSet S) (hc : q.Coprime p) : volume.real S ≤ ratio p ^ d := by
  have hp := NeZero.pos p
  have ht := theta_pos p
  apply drop_linear (A := d*(p:ℝ)^2) (by unfold ratio; positivity)
  intro k hk
  have h := (finite_grid hS hs hc k).trans (r_le_pow p (k*d) (Nat.mul_pos hk hd))
  rw [div_le_iff₀' (by positivity), Nat.cast_mul, mul_assoc (k:ℝ), pow_mul] at h
  rw [mul_comm k d, pow_mul] at h
  rw [ratio, ← pow_mul, div_pow, pow_mul ((p:ℝ)^2), ← mul_div_assoc,
    le_div_iff₀' (by positivity)]
  exact h

lemma best_spec {P : Block d → Prop} (h : P ∅) {a : ℝ} :
    best P ≤ a ↔ ∀ S : Block d, MeasurableSet S → P S → volume.real S ≤ a := by
  constructor
  · exact fun ha S hS hs => (le_csSup (s := {t | ∃ S : Block d, MeasurableSet S ∧ P S ∧ t = volume.real S})
      ⟨1, by rintro _ ⟨_,_,_,rfl⟩; exact measureReal_le_one⟩ ⟨S,hS,hs,rfl⟩).trans ha
  · intro H
    refine csSup_le ⟨_,∅, MeasurableSet.empty,h,rfl⟩ ?_
    rintro _ ⟨S,hS,hs,rfl⟩
    exact H S hS hs

lemma best_bounds {P : Block d → Prop} (h : P ∅) : 0 ≤ best P ∧ best P ≤ 1 := by
  refine ⟨?_,(best_spec h).mpr (fun _ _ _ => measureReal_le_one)⟩
  exact measureReal_nonneg.trans ((best_spec h).mp le_rfl ∅ MeasurableSet.empty h)

lemma empty_steps (d : ℕ) : CornersLift (∅ : Block d) :=
  ⟨1,one_pos,fun _ _ _ h => False.elim h⟩

lemma empty_common (d : ℕ) : Common (∅ : Block d) :=
  ⟨_,lift_canonical 1 d,fun _ _ h => False.elim h⟩

lemma w_bounds (d : ℕ) : 0 ≤ w d ∧ w d ≤ 1 := best_bounds (empty_steps d)
lemma v_bounds (d : ℕ) : 0 ≤ v d ∧ v d ≤ 1 := best_bounds (empty_common d).sums
lemma v₀_bounds (d : ℕ) : 0 ≤ v₀ d ∧ v₀ d ≤ 1 := best_bounds (empty_common d)

lemma cLift_nonneg : 0 ≤ cLift := by
  apply (Real.rpow_nonneg (w_bounds 1).1 (1⁻¹:ℝ)).trans
  unfold cLift
  refine le_csSup ?_ ⟨1,one_pos,by simp⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨n,_,rfl⟩
  exact Real.rpow_le_one (w_bounds n).1 (w_bounds n).2 (by positivity)

lemma volume_le_lift (hd : 0 < d) (hS : MeasurableSet S) (h : CornersLift S) :
    volume.real S ≤ cLift^d := by
  have hh : w d ^ (d⁻¹:ℝ) ≤ cLift := by
    unfold cLift
    refine le_csSup ?_ ⟨d,hd,rfl⟩
    refine ⟨1,?_⟩
    rintro _ ⟨n,_,rfl⟩
    exact Real.rpow_le_one (w_bounds n).1 (w_bounds n).2 (by positivity)
  have hh' := pow_le_pow_left₀ (Real.rpow_nonneg (w_bounds d).1 _) hh d
  rw [Real.rpow_inv_natCast_pow (w_bounds d).1 hd.ne'] at hh'
  exact (best_spec (empty_steps d)).mp hh' S hS h

instance primes_neBot : primes.NeBot :=
  frequently_iff_neBot.mp (frequently_atTop.mpr Nat.exists_infinite_primes)

theorem ev_prime : ∀ᶠ p in primes, Nat.Prime p :=
  le_principal_iff.mp (inf_le_right (a := (atTop : Filter ℕ)))

lemma ratio_pos (p : ℕ) [NeZero p] : 0 < ratio p := by
  have hp := NeZero.pos p
  exact div_pos (theta_pos p) (by positivity)

lemma ratio_lower : IsBoundedUnder (· ≥ ·) primes ratio := by
  refine isBoundedUnder_of_eventually_ge (a := 0) ?_
  filter_upwards [ev_prime] with p hp
  have : NeZero p := ⟨hp.ne_zero⟩
  exact (ratio_pos p).le

lemma ratio_upper : ∀ᶠ p in primes, ratio p ≤ 1 := by
  filter_upwards [ev_prime] with p hp
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := hp.pos
  exact (div_le_one (by positivity)).mpr (theta_le p)

theorem prime_bounds :
    cLift ≤ liminf ratio primes ∧ liminf ratio primes ≤ limsup ratio primes ∧
    limsup ratio primes ≤ 1 := by
  have hu := isBoundedUnder_of_eventually_le ratio_upper
  refine ⟨?_, liminf_le_limsup hu ratio_lower,
    limsup_le_of_le ratio_lower.isCoboundedUnder_le ratio_upper⟩
  unfold cLift
  refine csSup_le ⟨_,1,one_pos,rfl⟩ ?_
  rintro _ ⟨d,hd,rfl⟩
  apply le_of_pow_le_pow_left₀ hd.ne'
  · apply le_liminf_of_le hu.isCoboundedUnder_ge
    filter_upwards [ev_prime] with p hp
    have : NeZero p := ⟨hp.ne_zero⟩
    exact (ratio_pos p).le
  rw [Real.rpow_inv_natCast_pow (w_bounds d).1 hd.ne']
  apply (best_spec (empty_steps d)).mpr
  rintro S hS ⟨q,hq,hs⟩
  have h : volume.real S ^ (d⁻¹ : ℝ) ≤ liminf ratio primes := by
    apply le_liminf_of_le hu.isCoboundedUnder_ge
    filter_upwards [ev_prime,(eventually_gt_atTop q).filter_mono
      (show primes ≤ atTop from inf_le_left)] with p hp hqp
    have : NeZero p := ⟨hp.ne_zero⟩
    have hc := hp.coprime_iff_not_dvd.mpr fun e => hqp.not_ge (Nat.le_of_dvd hq e)
    apply le_of_pow_le_pow_left₀ hd.ne' (ratio_pos p).le
    rw [Real.rpow_inv_natCast_pow measureReal_nonneg hd.ne']
    exact hs.bound hd hS hc.symm
  have he := pow_le_pow_left₀ (Real.rpow_nonneg measureReal_nonneg _) h d
  rwa [Real.rpow_inv_natCast_pow measureReal_nonneg hd.ne'] at he

lemma lift_le_one : cLift ≤ 1 :=
  prime_bounds.1.trans (prime_bounds.2.1.trans prime_bounds.2.2)

lemma exists_block {P : Block d → Prop} (hp : P ∅) (hd : 0 < d) {a : ℝ} (ha : 0 < a)
    (h : a < best P ^ (d⁻¹:ℝ)) :
    ∃ S : Block d, MeasurableSet S ∧ P S ∧ a^d < volume.real S := by
  by_contra! hn
  have he := (best_spec hp).mpr fun S hS hs => hn S hS hs
  have hv := pow_lt_pow_left₀ h ha.le hd.ne'
  rw [Real.rpow_inv_natCast_pow (best_bounds hp).1 hd.ne'] at hv
  exact hv.not_ge he

lemma exists_steps {a : ℝ} (hp : 0 < a) (ha : a < cLift) :
    ∃ d q : ℕ, ∃ S : Block d, 0 < d ∧ 0 < q ∧ MeasurableSet S ∧ Steps q S ∧
      a^d < volume.real S := by
  have ht : ∃ d : ℕ, 0 < d ∧ a < w d ^ (d⁻¹:ℝ) := by
    by_contra! e
    exact ha.not_ge (csSup_le ⟨_,1,one_pos,rfl⟩ (by rintro _ ⟨d,hd,rfl⟩; exact e d hd))
  obtain ⟨d,hd',hv⟩ := ht
  obtain ⟨S,hS,⟨q,hq,hs⟩,hv⟩ := exists_block (empty_steps d) hd' hp hv
  exact ⟨d,q,S,hd',hq,hS,hs,hv⟩

end Corners
