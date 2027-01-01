module

public import Shannon.ShortSlope
public import Shannon.ReturnRetest
public import Shannon.ParityLimit
public import Shannon.ShortBlend

@[expose] public section

/-!
# The contribution of ordinary and marked flags at rank four

Start with the rank-zero estimate, then apply the single-row
and joint tests through rank four. Keep their contributions
separate until we take the mixture in `exact_price`.
-/

noncomputable section
namespace Shannon.Axial.Wave
open Tensor Target Layer Layer.Active Flags

open Layer.Active.Return

variable {V : Global cap} {q c : ℝ} {ι : Type} [Fintype ι] {k : ℕ}

def leafRate (V : Global cap) (q : ℝ) := 0.11875 * capacity C3 * blend V q

lemma leafRate_pos (V : Global cap) (hq : 0 ≤ q) (hq' : q ≤ 1) : 0 ≤ leafRate V q :=
  mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_capacity C3_diag)))
    (le_trans (by norm_num) (blend_bounds V hq hq').1)

lemma leafPrice (hΓ : capacity C3 ≤ 9 / 4) (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : PointBound V q) :
    Leaf.Line V (leafRate V q) := by
  have h := prefix_bounds V hq hq' 2
  dsimp only at h
  let e := 31 / 32 * (prefixPrice V q 2).2
  have he : 0 ≤ e := by unfold e; linarith
  have bound : RankBound V e := by
    refine Active.rank (b := 4) (v := (prefixPrice V q 2).2) ?_ (by decide) he
      (by unfold e; linarith) (by unfold e; norm_num)
    intro I inst
    exact (prefix_valid I (((every_point I hp).restrict none).low) 2).1.univ
  refine Leaf.slope he bound (leafRate_pos V hq hq') ?_ ?_
  · unfold leafRate
    have v := blend_bounds V hq hq'
    nlinarith only [mul_le_mul_of_nonneg_right hΓ (show 0 ≤ blend V q by linarith), v.2]
  · have u : 2.718282 * 0.11875 * blend V q ≤ e / 3 := by
      unfold e
      linarith [(blend_le V hq hq').1]
    unfold leafRate
    linarith only [mul_le_mul_of_nonneg_left u (zero_le_one.trans (one_le_capacity C3_diag))]

def extraOne (V : Global cap) (c : ℝ) := discount V 0.4 * (1 / 2 * (c / 2))
def extraTwo (V : Global cap) (c : ℝ) := discount V 0.1 * (3 / 4 * extraOne V c)
def extraThree (V : Global cap) (c : ℝ) := discount V 0.03 * (7 / 8 * extraTwo V c)
def extraFour (V : Global cap) (c : ℝ) := discount V 0.01 * (15 / 16 * extraThree V c)

lemma extra_pos (V : Global cap) (hc : 0 ≤ c) :
    0 ≤ extraOne V c ∧ 0 ≤ extraTwo V c ∧ 0 ≤ extraThree V c ∧ 0 ≤ extraFour V c := by
  have u : 0 ≤ extraOne V c :=
    mul_nonneg (discount_pos V (by norm_num) (by norm_num)).le (by positivity)
  have v : 0 ≤ extraTwo V c :=
    mul_nonneg (discount_pos V (by norm_num) (by norm_num)).le (by positivity)
  have r : 0 ≤ extraThree V c :=
    mul_nonneg (discount_pos V (by norm_num) (by norm_num)).le (by positivity)
  exact ⟨u, v, r, mul_nonneg (discount_pos V (by norm_num) (by norm_num)).le (by positivity)⟩

lemma extra_second (hq : 1 / 2 ≤ q) (hu : q ≤ 1) (hp : Entry (ι → F) (some k) V q)
    (hc : 0 ≤ c) (h : Leaf.Line V c) :
    Return.Bound (ι → F) k V 2 (second V q) (extraTwo V c) := by
  have u : Return.Bound (ι → F) k V 1 (gateValue V q / 8) (extraOne V c) := by
    have p : Marginal (E := ι → F) (γ := Unit) 0 (fun _ _ => True) 1 := by
      intro T _; simp [ind]
    have b := (Return.Bound.initial (n := k) (ι → F) h).reduce (e := 0.4)
      (by positivity) (v := q) (χ := fun (_ : Unit) _ => True) (p := 1)
      (by norm_num; linarith) p hp zero_lt_one le_rfl (by norm_num; linarith) (by intro; linarith)
    dsimp only at b
    simp only [sub_self, zero_mul, zero_div, add_zero] at b
    convert b using 1
    · rw [gateValue, A, A, div_eq_inv_mul, ← signed.scale V _ (by norm_num : 0 ≤ (8 : ℝ)⁻¹)]
      congr 1
      funext i
      fin_cases i <;> simp <;> ring
    · unfold extraOne discount; ring
  have w := (Projective.full V 15 ι).restrict (some k)
  have p : Marginal (E := ι → F) (γ := Unit) 1 (fun _ _ => True) 1 := by
    intro U _; simp [ind]
  have hl := arm_lower V hq
  unfold arm at hl
  have b := u.reduce (e := 0.1) (extra_pos V hc).1 (p := 1)
    (v := Projective.fraction V 15) (by norm_num; linarith [(Projective.range V 15).1])
    p w.low zero_lt_one le_rfl (by norm_num; linarith [(Projective.range V 15).1]) (by simp)
  dsimp only at b
  simp only [sub_self, zero_mul, zero_div, add_zero] at b
  convert b using 1
  · unfold second arm
    congr 1 <;> ring
  · unfold extraTwo discount; ring

/-! ## Carrying the return to rank four -/

/-- An increment for ordinary flags can be carried alongside the
separate allowance for the terminal class. -/
private lemma weaken {a b l : ℝ} {d : ℕ}
    (v : Return.Bound (ι → F) k V d b l) (hab : a ≤ b) : Return.Bound (ι → F) k V d a l := by
  intro β G L s m t x f r w h p hw
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hab
    (Finset.sum_nonneg fun i _ => hw i)) le_rfl) le_rfl).trans (v h p hw)

/-- Propagate an improvement in the incoming active price and a
second improvement in the branch selected by the two rows. -/
def pushGain (V : Global cap) (j x z v : ℝ) := discount V j * ((1 - x) * (z + x * v / 2))

def lift₃ (V : Global cap) := pushGain V 0.03 (1 / 8) 0 (lowGain₂ V)
def lift₄ (V : Global cap) := pushGain V 0.01 (1 / 16) (lift₃ V) (lowGain₃ V)
def extraBlend (V : Global cap) := 193 / 256 * lift₄ V + 945 / 3968 * lift₃ V

lemma lift_pos (V : Global cap) :
    0 ≤ lowGain₂ V ∧ 0 ≤ lowGain₃ V ∧ 0 ≤ lift₃ V ∧ 0 ≤ lift₄ V := by
  have u : 0 ≤ lowGain₂ V := by
    unfold lowGain₂
    exact mul_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (discount_pos V (by norm_num) (by norm_num)).le)
  have v : 0 ≤ lowGain₃ V := by
    unfold lowGain₃
    exact mul_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (discount_pos V (by norm_num) (by norm_num)).le)
  have f : 0 ≤ lift₃ V := by
    unfold lift₃ pushGain
    apply mul_nonneg (discount_pos V (by norm_num) (by norm_num)).le
    exact mul_nonneg (by norm_num) (by positivity)
  refine ⟨u, v, f, ?_⟩
  unfold lift₄ pushGain
  apply mul_nonneg (discount_pos V (by norm_num) (by norm_num)).le
  exact mul_nonneg (by norm_num) (by positivity)

/-- The gain from a further thinning more than covers its share of
the loss in `blend_compare`. Expand at the lower bound 4/5 for the rate.
All coefficients of the resulting cubic are nonnegative. -/
lemma extra_blend (V : Global cap) (h : 4 / 5 ≤ rate V) :
    0.084285 * (43 / 625) ≤ extraBlend V := by
  unfold extraBlend lift₄ lift₃ pushGain lowGain₂ lowGain₃ discount
  linarith only [h, sq_nonneg (rate V - 4 / 5), pow_nonneg (sub_nonneg.mpr h) 3]

private lemma extra_step {n : ℕ} {l e z r δ : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (v : Return.Bound (ι → F) k V (n + 2) ((prefixPrice V q n).2 + z * δ) l) (hl : 0 ≤ l)
    (a : LowValue (E := ι → F) (some k) V (n + 2) Active.Wave.either (lowPrice V q n + r * δ))
    (he₀ : 0 ≤ e)
    (ht : (1 / 2 ^ (n + 3)) / 4 ≤ (prefixPrice V q (n + 1)).1)
    (he : (1 - (1 / 2 ^ (n + 3)) ^ 2) * (1 / 2 ^ (n + 3)) ^ 2 / 2 ≤ e *
      (prefixPrice V q (n + 1)).1) :
    Return.Bound (ι → F) k V (n + 1 + 2)
      ((prefixPrice V q (n + 1)).2 + pushGain V e (1 / 2 ^ (n + 3)) z r * δ)
      (discount V e * ((1 - 1 / 2 ^ (n + 3)) * l)) := by
  let x : ℝ := 1 / 2 ^ (n + 3)
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega))
  let g := (1 - x) * (z + x * r / 2) * δ
  have hg : 0 ≤ g := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx'.le) (by positivity)) hδ
  have eq : (1 - x) * ((prefixPrice V q n).2 + z * δ + x * (lowPrice V q n + r * δ) / 2) =
      (prefixPrice V q (n + 1)).1 + g := by
    rw [prefixPrice]
    simp only [lowPrice, g, x]
    ring
  have hg' := le_add_of_nonneg_right (a := (prefixPrice V q (n + 1)).1) hg
  have b := v.reduce (e := e) hl (by rw [eq]; exact he.trans (mul_le_mul_of_nonneg_left hg' he₀))
    (Active.Wave.marginal (ι → F) (n + 2)) a (show 0 < 1 - x ^ 2 by nlinarith)
    (by linarith [sq_nonneg x]) (by rw [eq]; exact ht.trans hg') (by simp)
  refine weaken b ?_
  have f := prefix_shift hg (lt_of_lt_of_le (by positivity) ht) he
  rw [eq]
  unfold pushGain
  rw [mul_assoc]
  exact f

open Layer.Active.Chain.Twin

def normal (V : Global cap) (q c δ : ℝ) :=
  price 4 ((prefixPrice V q 2).2 + lift₄ V * δ) (extraFour V c)
def paired (V : Global cap) (q c δ : ℝ) :=
  63 / 64 * (den 4 * amount 3 ((prefixPrice V q 1).2 + lift₃ V * δ) (extraThree V c)) +
    1 / 64 * normal V q c δ

lemma with_returns (k : ℕ) (hc : 0 ≤ c) (h : Leaf.Line V c) :
    let v := Short.entry V k
    let δ := Short.surplus V k
    Inputs (ι → F) V k (normal V v c δ) (paired V v c δ) := by
  intro v δ
  have hq : 1 / 2 ≤ v := (Short.entry_bounds V k).1
  have hq' : v ≤ 1 := (Short.entry_bounds V k).2
  have u : 0 ≤ v := by linarith
  have t := extra_pos V hc
  obtain ⟨a, b', f, g⟩ := lift_pos V
  have hδ : 0 ≤ δ := Short.surplus_pos V k
  have h₂ : Return.Bound (ι → F) k V (0 + 2) ((prefixPrice V v 0).2 + 0 * δ) (extraTwo V c) := by
    rw [zero_mul, add_zero]
    exact extra_second hq hq' (Short.valid V _ k) hc h
  have h₃ : Return.Bound (ι → F) k V (1 + 2) ((prefixPrice V v 1).2 + lift₃ V * δ)
    (extraThree V c) := by
    convert extra_step le_rfl a hδ h₂ t.2.1
      (low_shift V k ι fun _ h₁ _ h₂ => (low_gains V h₁ h₂).1) (e := 0.03)
      (by norm_num) (by norm_num; linarith [(early_floors V hq).1])
      (by norm_num; linarith [(early_floors V hq).1]) using 1
    all_goals norm_num [extraThree, lift₃]
  have hv := (early_floors V hq).2.1
  have h₄ : Return.Bound (ι → F) k V 4 ((prefixPrice V v 2).2 + lift₄ V * δ) (extraFour V c) := by
    convert extra_step f b' hδ h₃ t.2.2.1
      (low_shift V k ι fun _ h₁ _ h₂ => (low_gains V h₁ h₂).2) (e := 0.01)
      (by norm_num) (by norm_num; linarith) (by norm_num; linarith) using 1
    all_goals norm_num [extraFour, lift₄]
  have ha : 0 ≤ (prefixPrice V v 2).1 := by linarith
  have v₄ := add_nonneg (ha.trans (prefix_bounds V u hq' 2).2.1) (mul_nonneg g hδ)
  refine ⟨fun _ hd => (basic h₄ hd).plan hd v₄ t.2.2.2, ?_⟩
  have s : 0 ≤ (prefixPrice V v 1).2 := by
    have w := prefix_bounds V u hq' 1
    dsimp only at w
    linarith [(early_floors V hq).1]
  convert retest h₃ h₄ (add_nonneg s (mul_nonneg f hδ)) t.2.2.1 v₄ t.2.2.2 using 1
  norm_num [paired, normal, price, den, Chain.dyad]
  ring

end Shannon.Axial.Wave

/-!
## The ordinary and marked contributions at rank four

The two single-row tests have total weight 3/4 and the joint test
has weight 1/4. Expand this mixture in `exact_price`, then average
over the number of outside coordinates in `lower_gain`. These are
the coefficients used in `CrossPower` for two exceptional letters.
-/

namespace Shannon.Axial.Wave.Two
open Tensor Target Layer Layer.Active Chain.Twin

variable {V : Global cap} {q : ℝ}

def bonus (V : Global cap) (z : ℝ) :=
  48987832540941 / 144678138029277184 * capacity C3 * z *
    (0.6 + 0.4 * rate V) * (0.9 + 0.1 * rate V) * (0.97 + 0.03 * rate V) *
      (31907 / 32100 + 193 / 32100 * rate V)

/-- Surviving flags earn the extra weight in `boost`. Collect their
contribution with the base coefficient of the two tests. -/
def gainFactor (x : ℝ) := 65792880225 / 68452089856 + 2659209631 / 68452089856 * x

def ordinaryPart (V : Global cap) (x z w : ℝ) :=
  gainFactor x * (2023711 / 2105344 * z + bonus V w) +
    x * (130305 / 33554432) * (Parity.width V)⁻¹ * (2 * Normal.factor V)

/-- The weights of the secant at the first cut and of the uniform slope
at the three subsequent cuts, after the two tests are combined. -/
def markPart (V : Global cap) :=
  secant V * (166229995365 / 17592186044416) + rate V * (324311732955 / 17592186044416)

def ordinaryGain (V : Global cap) (x q : ℝ) (n : ℕ) :=
  ordinaryPart V x (blend V (Short.effective V n)) (blend V q)

def base (V : Global cap) (q : ℝ) (k : ℕ) :=
  normal V (Short.entry V k) (leafRate V q) (Short.surplus V k)

def dual (V : Global cap) (q : ℝ) (k : ℕ) :=
  paired V (Short.entry V k) (leafRate V q) (Short.surplus V k)

lemma exact_price (u : Contact V) (q v δ : ℝ) :
    ordinaryPart V u.x (blend V v + extraBlend V * δ) (blend V q) =
      ordinary V (fun _ => normal V v (leafRate V q) δ)
        (fun _ => paired V v (leafRate V q) δ) (boost u) 0 * u.x := by
  unfold ordinaryPart gainFactor bonus Chain.Twin.ordinary paired normal Return.price Return.amount
    extraFour extraThree extraTwo extraOne discount leafRate blend extraBlend
  norm_num [gain, rewardPart, Chain.dyad, den, normalRate, Parity.width, Parity.slope, boost]
  have := u.xp
  field_simp
  ring

lemma lower_gain (u : Contact V) (hΓ : capacity C3 ≤ 9 / 4) (q : ℝ) (n : ℕ) :
    ordinaryGain V u.x q n ≤ bin n (ordinary V (base V q) (dual V q) (boost u)) * u.x := by
  let F := fun i => blend V (Short.mix V i)
  have hx : 0 ≤ gainFactor u.x := by have := u.xp; unfold gainFactor; positivity
  let R := fun i => ordinaryPart V u.x (F i) (blend V q)
  have e : ordinaryGain V u.x q n ≤ bin n R := by
    have h : blend V (Short.effective V n) ≤ bin n F :=
      blend_bin V n _ (Short.mix_bounds V)
    unfold R ordinaryGain ordinaryPart
    rw [bin.add, bin.const, bin.mul, bin.add, bin.const, bin.mul]
    gcongr
  rw [mul_comm _ u.x, ← bin.mul]
  refine e.trans (bin.mono _ fun k _ => ?_)
  let v := Short.entry V k
  let δ := Short.surplus V k
  have hv : v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (by norm_num) (Short.entry_bounds V k).1, (Short.entry_bounds V k).2⟩
  have hd : 0 ≤ δ := Short.surplus_pos V k
  have f : F k ≤ blend V v + extraBlend V * δ := by
    have h := blend_compare V hv hv (show 0 ≤ 43 / 625 * δ by positivity)
      (w := v + 43 / 625 * δ) (by linarith)
    have a : 0.084285 * (43 / 625) ≤ extraBlend V := by
      exact extra_blend V (by linarith [rate_of_two V (by norm_num) ((two V).trans hΓ)])
    change blend V (v + 43 / 625 * δ) ≤ _
    linarith only [h, mul_le_mul_of_nonneg_right a hd]
  rw [mul_comm u.x]
  refine le_trans ?_ (exact_price u q v δ).le
  unfold R ordinaryPart
  gcongr

end Shannon.Axial.Wave.Two
