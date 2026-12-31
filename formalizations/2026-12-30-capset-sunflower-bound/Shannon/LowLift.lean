module

public import Shannon.ShortSlope
public import Shannon.ShortHigher

@[expose] public section

/-!
# A second halving of the outside count

The point entry decreases with the number of available axes. A local
lower estimate for a signed selector therefore holds on all the
components obtained by thinning. Taking the binomial mean keeps the
increment on precisely the low arm.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {V : Global cap} {q b : ℝ} {d k : ℕ}

lemma bin.decreasing {f : ℕ → ℝ} (h : Antitone f) : Antitone (fun n => bin n f) := by
  apply antitone_nat_of_succ_le
  intro n
  have e := bin.mono n (f := fun i => f (i+1)) (g := f) fun i _ => h (Nat.le_succ i)
  change bin (n+1) f ≤ bin n f
  rw [bin]
  linarith only [e]

namespace Short

private lemma seed_anti : Antitone seed := by
  apply antitone_nat_of_succ_le
  intro n
  match n with
  | 0 | 1 => norm_num [seed]
  | n+2 =>
    rw [seed,seed]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num)
      (by omega))

private lemma gain_anti (hb : 0 ≤ b) (hb' : b ≤ 1) (d : ℕ) : Antitone (gain b d) := by
  induction d with
  | zero => exact seed_anti
  | succ d ih =>
    apply antitone_nat_of_succ_le
    rintro (_ | n)
    · rw [(small b _).2,(small b _).1]; norm_num
    have u : bin (n+1+1) (gain b d) ≤ bin (n+1) (gain b d) := bin.decreasing ih (Nat.le_succ _)
    have w := mul_le_mul_of_nonneg_left (seed_anti (Nat.le_succ (n+1))) (sub_nonneg.mpr hb')
    rw [gain]
    simp only [debit]
    linarith only [w,mul_le_mul_of_nonneg_left u hb]

lemma entry_anti (h : PointLine V q b) (d : ℕ) : Antitone (entry q b d) := by
  apply bin.decreasing
  have hn : 0 ≤ budget q := le_trans (by linarith [h.lo]) (budget_bounds h).1
  exact fun _ _ e => add_le_add le_rfl (mul_le_mul_of_nonneg_left (gain_anti h.pos.le h.le d e) hn)

def surplus (q b : ℝ) (d k : ℕ) := bin k (entry q b d) - entry q b d k

lemma surplus_pos (h : PointLine V q b) (d k : ℕ) : 0 ≤ surplus q b d k := by
  unfold surplus
  exact sub_nonneg.mpr ((bin.const k (entry q b d k)).symm.le.trans
    (bin.mono k fun _ hi => entry_anti h d hi))

lemma mean_surplus (q b : ℝ) (d n : ℕ) :
    bin n (surplus q b d) = budget q * (series b d (1/8) n - series b d (1/4) n) := by
  have e : (fun i => bin i (entry q b d)) = fun i => q+budget q*series b d (1/4) i :=
    funext (mean_entry q b d)
  change bin n (fun i => bin i (entry q b d) - entry q b d i) = _
  rw [bin.sub _ (fun i => bin i (entry q b d)),e,bin.add,bin.const,bin.mul,bin_series,mean_entry]
  norm_num
  ring

end Short
end Shannon.Layer.Active

namespace Shannon.Axial.Wave
open Tensor Target Layer Layer.Active Flags

variable {V : Global cap} {q b r : ℝ} {d k n : ℕ}

lemma low_shift (h : PointLine V q b) (d k : ℕ) (ι : Type) [Fintype ι]
    (e : ∀ v ≥ 1/4, ∀ u ≥ v, lowPrice V v n + r*(u-v) ≤ lowPrice V u n) :
    LowValue (E := ι → F) (some k) V (n+2) Active.Wave.either
      (lowPrice V (Short.entry q b d k) n + r*Short.surplus q b d k) := by
  let z i := lowPrice V (Short.entry q b d i) n
  have localPrice (i) : ScopedValue (E := ι → F) (some i) V (n+2) Active.Wave.either (z i) := by
    have a := Short.entry_bounds h d i
    exact (prefix_valid (le_trans (by linarith [h.lo]) a.1) a.2 ι (Short.valid _ h d i) n).2
  have w := low_thin localPrice k
  let v := Short.entry q b d k
  have le : lowPrice V v n + r*Short.surplus q b d k ≤ bin k z := by
    let p i := lowPrice V v n + r*(Short.entry q b d i - v)
    refine le_trans (b := bin k p) ?_ (bin.mono k fun i hi =>
      e v (h.lo.trans (Short.entry_bounds h d k).1) _ (Short.entry_anti h d hi))
    unfold p Short.surplus
    rw [bin.add,bin.const,bin.mul,bin.sub k (Short.entry q b d) (fun _ => v),bin.const]
  intro β G L s c f a hc
  refine le_trans ?_ (w f a hc)
  have hx : 0 ≤ 1 - (1:ℝ)/2^(n+2+1) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by positivity))
    (Finset.sum_nonneg fun i _ => hc i)

end Shannon.Axial.Wave
