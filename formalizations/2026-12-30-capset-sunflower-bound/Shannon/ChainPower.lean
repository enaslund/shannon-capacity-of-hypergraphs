module

public import Shannon.ShortSlope
public import Shannon.ChainBinomial
public import Shannon.ParityCost

@[expose] public section

/-!
# Rank four with promotions

The delayed flags contribute half the ordered slope, with a
correction for flags on which previous rows were dependent.
-/

noncomputable section
namespace Shannon.Axial.Wave
open Tensor Target Layer Layer.Active

variable {V : Global cap} {q : ℝ}

def ordinaryPart (V : Global cap) (z : ℝ) :=
  11811/579338240000 + 35433/6815744000*rate V +
  12759817/13260000*z + 127/65280*(Parity.width V)⁻¹

def markPart (V : Global cap) := rate V * (7/512)
def singlePart : ℝ := 264714991/268435456

private lemma coefficients (V : Global cap) (z : ℝ) :
    let D := 31/32 * four (rate V) z
    D-Chain.loss V D 4 = ordinaryPart V z := by
  norm_num [Chain.loss,Chain.reserve,Chain.dyad,ordinaryPart,Parity.width,
    Parity.slope,four]
  ring

def ordinaryGain (V : Global cap) (q b : ℝ) (d n : ℕ) :=
  ordinaryPart V (score V q) + 12759817/13260000*shortBonus V*Short.budget q*Short.series b d (1/4) n

private def principal (V : Global cap) (q b : ℝ) (d k : ℕ) :=
  31/32 * four (rate V) (score V (Short.entry q b d k))

private lemma lower_gain {b : ℝ} (h : PointLine V q b) (d n : ℕ) :
    ordinaryGain V q b d n ≤ bin n (Chain.gain V (principal V q b d) 4) := by
  let c : ℝ := 12759817/13260000*shortBonus V
  let f (k : ℕ) := ordinaryPart V (score V q) + c*(Short.entry q b d k-q)
  refine le_trans (b := bin n f) ?_ (bin.mono _ ?_)
  · unfold f
    rw [bin.add,bin.const,bin.mul,bin.sub _ (Short.entry q b d) (fun _ => q),bin.const,
      Short.mean_entry]
    unfold c ordinaryGain
    exact le_of_eq (by ring)
  · intro i _
    have e := score_gain V h.lo (Short.entry_bounds h d i).1
    unfold Chain.gain principal
    rw [coefficients]
    unfold f c ordinaryPart
    linarith only [e]

theorem promoted {β : ℝ} (h : PointLine V q β) (d : ℕ)
    (n : ℕ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) (hc : 0 < c) :
    (a+b)^n * (capacity C3 / 3 * S V
      (ordinaryGain V q β d n * ((n+1:ℕ) * c) + markPart V * (a+b))
      (singlePart * (a+b))) ≤ K V a b c ^ (n+1) := by
  have e : K V ((a+b)/2) ((a+b)/2) c = (a+b) * K V (1/2) (1/2) (c/(a+b)) := by
    rw [K,K,← ternary.scale V _ hab.le]
    congr 1
    funext i
    fin_cases i <;> simp [mul_div_cancel₀ c hab.ne'] <;> ring
  let I := Chain.Axes (Fin (n+1)) 4
  let D := principal V q β d
  have H (k : ℕ) : Chain.Input (I → Flags.F) V k 4 (D k) :=
    four_bound ((show 0 ≤ q by linarith [h.lo]).trans (Short.entry_bounds h d k).1)
      (Short.entry_bounds h d k).2 I (Short.valid _ h d k)
  have p := Chain.mixed_product V H (by decide) (fun _ : Fin (n+1) => c/(a+b))
    (fun _ => (div_pos hc hab).le)
  rw [show Chain.lower 4 = 7/512 by norm_num [Chain.lower,Chain.dyad],
    show 1-Chain.upper 4 = singlePart by
      norm_num [Chain.upper,Chain.share,Chain.product,Chain.dyad,singlePart]] at p
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.prod_const] at p
  have bound := mul_le_mul_of_nonneg_left p (pow_nonneg hab.le (n+1))
  rw [← mul_pow,← e] at bound
  refine le_trans ?_ (bound.trans (pow_le_pow_left₀ (ternary.nonneg V _) (balance V ha hb hc) _))
  have eq : ∀ d m f y : ℝ, S V (d*(y*c)+m*(a+b)) (f*(a+b)) =
      (a+b) * S V (d*(y*(c/(a+b)))+m) f := by
    intro d m f y
    rw [S,S,← ordered.scale V _ hab.le]
    congr 1
    funext i
    fin_cases i <;> simp
    · field_simp
    · ring
  have r : S V (ordinaryGain V q β d n * ((n+1:ℕ) * c) + markPart V * (a+b))
        (singlePart * (a+b)) ≤
      S V (bin n (Chain.gain V D 4) * ((n+1:ℕ) * c) + markPart V * (a+b)) (singlePart * (a+b)) := by
    have e := mul_le_mul_of_nonneg_right (lower_gain h d n)
      (by positivity : (0:ℝ) ≤ (n+1:ℕ)*c)
    have hp : 0 ≤ bin n (Chain.gain V D 4) :=
      (bin.const n 0).symm.le.trans (bin.mono _ fun i _ => Chain.kept_nonneg V _ (H i).pos)
    have hm : 0 ≤ markPart V := by unfold markPart; linarith [rate_lower V]
    apply ordered.mono V
    · intro i; fin_cases i
      · change 0 ≤ bin n (Chain.gain V D 4) * ((n+1:ℕ)*c) + markPart V * (a+b)
        positivity
      · exact mul_nonneg (by norm_num [singlePart]) hab.le
    · intro i; fin_cases i
      · exact add_le_add e le_rfl
      · exact le_rfl
  have pos := div_nonneg (zero_le_one.trans (one_le_capacity C3_diag)) (by norm_num : (0:ℝ) ≤ 3)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r pos) (pow_nonneg hab.le n)).trans ?_
  rw [eq,markPart,pow_succ]
  exact le_of_eq (by ring)

end Shannon.Axial.Wave
