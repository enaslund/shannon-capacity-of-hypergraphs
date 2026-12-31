module

public import Shannon.ReturnSecond
public import Shannon.LowLift
public import Shannon.ReturnRetest
public import Shannon.TwinTerminal

@[expose] public section

/-!
# Carrying the return to rank four
-/

noncomputable section
namespace Shannon.Axial.Wave
open Tensor Target Layer Layer.Active Flags

open Layer.Active.Return

variable {V : Global cap} {q c : ℝ} {ι : Type} [Fintype ι] {k : ℕ}


lemma third_floor (V : Global cap) (hq : 1/4 ≤ q) : 0.183 ≤ (prefixPrice V q 1).1 := by
  have hl : 2+q ≤ gateValue V q := signed.lower V ![1,2+q,2+q] 1
  have u : arm V q ≤ second V q := signed.lower V ![1/32,arm V q,arm V q] 1
  have w : 0 ≤ A V ((1/8)^2) (second V q) (arm V q) := signed.nonneg V _
  have a : 0.21 ≤ arm V q := by unfold arm; linarith [(Projective.range V 15).1]
  norm_num [prefixPrice] at w ⊢
  linarith

lemma fourth_floor (V : Global cap) (hq : 1/4 ≤ q) (hq' : q ≤ 1) :
    0.17 ≤ (prefixPrice V q 2).1 := by
  have hl := third_floor V hq
  have u := (prefix_bounds V (by linarith) hq' 1).2.1
  change (prefixPrice V q 1).1 ≤ (prefixPrice V q 1).2 at u
  have w : 0 ≤ A V ((1/16)^2) (prefixPrice V q 1).2 (prefixPrice V q 1).1 :=
    signed.nonneg V _
  rw [prefixPrice]
  dsimp only
  norm_num at w ⊢
  linarith

/-- An increment for ordinary flags can be carried alongside the
separate allowance for the terminal class. -/
private lemma weaken {a b l : ℝ} {d : ℕ}
    (v : Return.Bound (ι → F) k V d b l) (hab : a ≤ b) : Return.Bound (ι → F) k V d a l := by
  intro β G L s m t x f r w h p hw
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hab
    (Finset.sum_nonneg fun i _ => hw i)) le_rfl) le_rfl).trans (v h p hw)

/-- Propagate an improvement in the incoming active price and a
second improvement in the branch selected by the two rows. -/
def pushGain (V : Global cap) (j x z v : ℝ) := discount V j * ((1-x)*(z+x*v/2))

def lift₃ (V : Global cap) := pushGain V 0.045 (1/8) 0 (lowGain₂ V)
def lift₄ (V : Global cap) := pushGain V 0.015 (1/16) (lift₃ V) (lowGain₃ V)
def extraBlend (V : Global cap) := 3/4 * lift₄ V + 3020/12483 * lift₃ V

lemma lift_pos (V : Global cap) :
    0 ≤ lowGain₂ V ∧ 0 ≤ lowGain₃ V ∧ 0 ≤ lift₃ V ∧ 0 ≤ lift₄ V := by
  have hp : ∀ j : ℝ, 0 ≤ j → j ≤ 1 → 0 ≤ discount V j := by
    intro j hj h
    unfold discount
    linarith only [h,mul_le_mul_of_nonneg_left (rate_lower V) hj]
  have u : 0 ≤ lowGain₂ V := by
    unfold lowGain₂
    exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (hp _ (by norm_num) (by norm_num)))
  have v : 0 ≤ lowGain₃ V := by
    unfold lowGain₃
    exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (hp _ (by norm_num) (by norm_num)))
  have f : 0 ≤ lift₃ V := by
    unfold lift₃ pushGain
    apply mul_nonneg (hp _ (by norm_num) (by norm_num))
    exact mul_nonneg (by norm_num) (by positivity)
  refine ⟨u,v,f,?_⟩
  unfold lift₄ pushGain
  apply mul_nonneg (hp _ (by norm_num) (by norm_num))
  exact mul_nonneg (by norm_num) (by positivity)

lemma extra_blend (V : Global cap) : 0.00630 * (0.34+0.66*rate V) ≤ extraBlend V := by
  have h : discount V 0.645 ≤ discount V 0.6 * discount V 0.045 := by
    unfold discount
    linarith only [sq_nonneg (1-rate V)]
  have u : discount V 0.66 ≤ discount V 0.645 * discount V 0.015 := by
    unfold discount
    linarith only [sq_nonneg (1-rate V)]
  have a : 0 ≤ discount V 0.015 := by unfold discount; linarith [rate_lower V]
  have y := mul_le_mul_of_nonneg_right h a
  unfold extraBlend lift₄ lift₃ pushGain lowGain₂ lowGain₃
  have g : 0.34+0.66*rate V = discount V 0.66 := by unfold discount; ring
  have r : discount V 0.66 ≤ discount V 0.645 := by unfold discount; linarith [rate_le V]
  have w : 0 ≤ discount V 0.66 := by unfold discount; linarith [rate_lower V]
  rw [g]
  linarith only [h,u,y,r,w]

private lemma extra_step {n : ℕ} {l e z r δ : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (v : Return.Bound (ι → F) k V (n+2) ((prefixPrice V q n).2 + z*δ) l) (hl : 0 ≤ l)
    (a : LowValue (E := ι → F) (some k) V (n+2) Active.Wave.either (lowPrice V q n + r*δ))
    (he₀ : 0 ≤ e)
    (ht : (1/2^(n+3))/4 ≤ (prefixPrice V q (n+1)).1)
    (he : (1-(1/2^(n+3))^2)*(1/2^(n+3))^2/2 ≤ e*(prefixPrice V q (n+1)).1) :
    Return.Bound (ι → F) k V (n+1+2)
      ((prefixPrice V q (n+1)).2 + pushGain V e (1/2^(n+3)) z r * δ)
      (discount V e*((1-1/2^(n+3))*l)) := by
  let x : ℝ := 1/2^(n+3)
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega))
  let g := (1-x)*(z+x*r/2)*δ
  have hg : 0 ≤ g := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx'.le) (by positivity)) hδ
  have eq : (1-x)*((prefixPrice V q n).2+z*δ+x*(lowPrice V q n+r*δ)/2) =
      (prefixPrice V q (n+1)).1 + g := by
    rw [prefixPrice]
    simp only [lowPrice,g,x]
    ring
  have hg' := le_add_of_nonneg_right (a := (prefixPrice V q (n+1)).1) hg
  have b := v.reduce (e := e) hl (by rw [eq]; exact he.trans (mul_le_mul_of_nonneg_left hg' he₀))
    (Active.Wave.marginal (ι → F) (n+2)) a (show 0 < 1-x^2 by nlinarith)
    (by linarith [sq_nonneg x]) (by rw [eq]; exact ht.trans hg')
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
  den 4 * amount 3 ((prefixPrice V q 1).2 + lift₃ V * δ) (extraThree V c)

lemma with_returns {b : ℝ} (p : PointLine V q b) (d k : ℕ) (hc : 0 ≤ c) (h : Leaf.Line V c) :
    let v := Short.entry q b d k
    let δ := Short.surplus q b d k
    Inputs (ι → F) V k (normal V v c δ) (paired V v c δ) := by
  intro v δ
  have hq : 1/4 ≤ v := p.lo.trans (Short.entry_bounds p d k).1
  have hq' : v ≤ 1 := (Short.entry_bounds p d k).2
  have u : 0 ≤ v := by linarith
  have t := extra_pos V hc
  obtain ⟨a,b',f,g⟩ := lift_pos V
  have hδ : 0 ≤ δ := Short.surplus_pos p d k
  have h₂ : Return.Bound (ι → F) k V (0+2) ((prefixPrice V v 0).2+0*δ) (extraTwo V c) := by
    rw [zero_mul,add_zero]
    exact extra_second hq (Short.valid _ p d k) hc h
  have h₃ : Return.Bound (ι → F) k V (1+2) ((prefixPrice V v 1).2+lift₃ V*δ) (extraThree V c) := by
    convert extra_step le_rfl a hδ h₂ t.2.1
      (low_shift p d k ι fun _ h₁ _ h₂ => (low_gains V h₁ h₂).1) (e := 0.045)
      (by norm_num) (by norm_num; linarith [third_floor V hq])
      (by norm_num; linarith [third_floor V hq]) using 1
    all_goals norm_num [extraThree,lift₃]
  have hv := fourth_floor V hq hq'
  have h₄ : Return.Bound (ι → F) k V 4 ((prefixPrice V v 2).2+lift₄ V*δ) (extraFour V c) := by
    convert extra_step f b' hδ h₃ t.2.2.1
      (low_shift p d k ι fun _ h₁ _ h₂ => (low_gains V h₁ h₂).2) (e := 0.015)
      (by norm_num) (by norm_num; linarith) (by norm_num; linarith) using 1
    all_goals norm_num [extraFour,lift₄]
  have ha : 0 ≤ (prefixPrice V v 2).1 := by linarith
  refine ⟨fun _ hd => (basic h₄ hd).plan hd
    (add_nonneg (ha.trans (prefix_bounds V u hq' 2).2.1) (mul_nonneg g hδ)) t.2.2.2,?_⟩
  have s : 0 ≤ (prefixPrice V v 1).2 := by
    have w := prefix_bounds V u hq' 1
    dsimp only at w
    linarith [third_floor V hq]
  exact retest h₃ (add_nonneg s (mul_nonneg f hδ)) t.2.2.1

end Shannon.Axial.Wave
