module

public import Shannon.ReturnFour
public import Shannon.ParityCost

@[expose] public section

/-!
# Rank four with two admissible promotions
-/

noncomputable section
namespace Shannon.Axial.Wave.Two
open Tensor Target Layer Layer.Active Chain.Twin

variable {V : Global cap} {q : ℝ}

def bonus (V : Global cap) (z : ℝ) :=
  12921292339621029/38280596832649216000 * capacity C3 * z *
    (0.55+0.45*rate V)*(0.85+0.15*rate V)*(0.955+0.045*rate V)*(62833/63400+567/63400*rate V)

def ordinaryPart (V : Global cap) (z : ℝ) :=
  2874699108440523/2990671627550720*z + bonus V z +
    64897/16711680*(Parity.width V)⁻¹*(2*Normal.factor V 6)

def markPart (V : Global cap) := rate V * (239390235/8589934592)
def singlePart : ℝ := 254143/262144

def ordinaryGain (V : Global cap) (q b : ℝ) (d n : ℕ) :=
  ordinaryPart V (blend V q) + 2874699108440523/2990671627550720*(0.34+0.66*rate V)*Short.budget q*
    (0.07749*Short.series b d (1/4) n + 0.00630*Short.series b d (1/8) n)

def base (V : Global cap) (q b : ℝ) (d k : ℕ) :=
  normal V (Short.entry q b d k) (leafRate V q) (Short.surplus q b d k)

def dual (V : Global cap) (q b : ℝ) (d k : ℕ) :=
  paired V (Short.entry q b d k) (leafRate V q) (Short.surplus q b d k)

lemma exact_price (V : Global cap) (q v δ : ℝ) :
    ordinaryPart V (blend V q) + 2874699108440523/2990671627550720 *
      (blend V v - blend V q + extraBlend V*δ) =
      ordinary V (fun _ => normal V v (leafRate V q) δ) (fun _ => paired V v (leafRate V q) δ) 0 := by
  unfold ordinaryPart bonus Chain.Twin.ordinary normal paired Return.price Return.amount
    extraFour extraThree extraTwo extraOne discount leafRate blend extraBlend
  norm_num [gain,debit,Chain.reserve,Chain.dyad,den,normalRate,Parity.width,Parity.slope]
  ring

lemma lower_gain {b : ℝ} (h : PointLine V q b) (d n : ℕ) :
    ordinaryGain V q b d n ≤ bin n (ordinary V (base V q b d) (dual V q b d)) := by
  let c : ℝ := 2874699108440523/2990671627550720
  let r := 0.00630*(0.34+0.66*rate V)
  let f (k : ℕ) := ordinaryPart V (blend V q) +
    c*(blendBonus V*(Short.entry q b d k-q) + r*Short.surplus q b d k)
  refine le_trans (b := bin n f) ?_ (bin.mono _ ?_)
  · unfold f
    rw [bin.add,bin.const,bin.mul,bin.add,bin.mul,
      bin.sub _ (Short.entry q b d) (fun _ => q),bin.const,Short.mean_entry,bin.mul,Short.mean_surplus]
    unfold c r ordinaryGain blendBonus
    exact le_of_eq (by ring)
  · intro i _
    have e := blend_gain V h.lo (Short.entry_bounds h d i).1
    have a := mul_le_mul_of_nonneg_right (extra_blend V) (Short.surplus_pos h d i)
    refine le_trans ?_ (exact_price V q (Short.entry q b d i) (Short.surplus q b d i)).le
    unfold f c r
    linarith only [e,a]

theorem promoted {β : ℝ} (h : PointLine V q β) (hΓ : capacity C3 ≤ 9/4)
    (hq : PointBound V q) (d : ℕ)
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
  let D := base V q β d
  let R := dual V q β d
  have H (k : ℕ) : Inputs (I → Flags.F) V k (D k) (R k) :=
    with_returns h d k (leafRate_pos V (by linarith [h.lo]) (by linarith [h.hi]))
      (leafPrice hΓ (by linarith [h.lo]) (by linarith [h.hi]) hq)
  have p := mixed_product V H (fun _ : Fin (n+1) => c/(a+b)) (fun _ => (div_pos hc hab).le)
  rw [show marksRate V = markPart V by norm_num [marksRate,markPart,payout,Chain.dyad]; ring,
    show 1-limit = singlePart by norm_num [limit,ratio,Chain.product,Chain.dyad,singlePart]] at p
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
      S V (bin n (ordinary V D R) * ((n+1:ℕ) * c) + markPart V * (a+b)) (singlePart * (a+b)) := by
    have e := mul_le_mul_of_nonneg_right (lower_gain h d n)
      (by positivity : (0:ℝ) ≤ (n+1:ℕ)*c)
    have hp : 0 ≤ bin n (ordinary V D R) :=
      (bin.const n 0).symm.le.trans (bin.mono _ fun i _ => add_nonneg
        (mul_nonneg (by norm_num) (gain_pos V ((H i).basic 1 le_rfl).pos))
        (mul_nonneg (by norm_num) (gain_pos V (H i).both.pos)))
    have hm : 0 ≤ markPart V := by unfold markPart; linarith [rate_lower V]
    apply ordered.mono V
    · intro i; fin_cases i
      · change 0 ≤ bin n (ordinary V D R) * ((n+1:ℕ)*c) + markPart V * (a+b)
        positivity
      · exact mul_nonneg (by norm_num [singlePart]) hab.le
    · intro i; fin_cases i
      · exact add_le_add e le_rfl
      · exact le_rfl
  have pos := div_nonneg (zero_le_one.trans (one_le_capacity C3_diag)) (by norm_num : (0:ℝ) ≤ 3)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r pos) (pow_nonneg hab.le n)).trans ?_
  rw [eq,markPart,pow_succ]
  exact le_of_eq (by ring)

end Shannon.Axial.Wave.Two
