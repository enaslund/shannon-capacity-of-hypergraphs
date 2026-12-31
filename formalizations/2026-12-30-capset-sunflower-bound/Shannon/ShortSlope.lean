module

public import Shannon.WaveRank
public import Shannon.ShortSeries

@[expose] public section

/-!
# Propagating the finite gain

Increasing both arms of a signed comparison loses at most the price
of its center under rescaling. At the three symmetric comparisons
the common center rate reduces this loss.
-/

noncomputable section
namespace Shannon.Axial.Wave
open Tensor Target Layer Layer.Active

variable {V : Global cap} {a b c d e g k r : ℝ}

private lemma grow (V : Global cap) (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c)
    (le : c ≤ b) (hg : 0 ≤ g) (hd : b+g ≤ d) (he : c+g ≤ e)
    (h : r*b ≤ A V a b c - a) : A V a b c + r*g ≤ A V a d e := by
  have hx : 0 ≤ d := by linarith
  have hy : 0 ≤ e := by linarith
  have u : A V 1 0 0 ≤ 1 := by
    have p := signed.upper V (w := ![1,0,0]) (by intro i; fin_cases i <;> norm_num)
    simpa [A,Fin.sum_univ_succ] using p
  have p : (b+g)*A V a b c ≤ b*A V a d e + (a*g)*A V 1 0 0 := by
    rw [A,A,A,← signed.scale V _ (by positivity : 0 ≤ b+g)]
    refine signed.mix V (by intro i; fin_cases i <;> simp [ha,hx,hy])
      (by intro i; fin_cases i <;> norm_num) hb.le (by positivity) ?_
    intro i
    fin_cases i <;> simp
    · exact le_of_eq (by ring)
    · linarith only [mul_le_mul_of_nonneg_left hd hb.le]
    · linarith only [mul_le_mul_of_nonneg_left he hb.le,mul_le_mul_of_nonneg_right le hg]
  apply le_of_mul_le_mul_left _ hb
  linarith only [p,mul_le_mul_of_nonneg_right h hg,
    mul_le_mul_of_nonneg_left u (mul_nonneg ha hg)]

def discount (V : Global cap) (k : ℝ) := 1-k*(1-rate V)

private lemma disc_le (V : Global cap) (hk : 0 ≤ k) : discount V k ≤ 1 :=
  sub_le_self _ (mul_nonneg hk (sub_nonneg.mpr (rate_le V)))

private lemma disc_pos (V : Global cap) (hk : 0 ≤ k) (he : k ≤ 1) : 0 < discount V k := by
  unfold discount
  linarith only [he,mul_le_mul_of_nonneg_left (rate_lower V) hk]

private lemma disp (V : Global cap) {j : ℝ} (hk : 0 ≤ k) (hj : 0 ≤ j) :
    discount V (j+k) ≤ discount V k * discount V j := by
  unfold discount
  linarith only [mul_nonneg (mul_nonneg hk hj) (sq_nonneg (1-rate V))]

private lemma symmetric (V : Global cap) (ha : 0 < a) (hb : 0 < b)
    (hg : 0 ≤ g) (hd : b+g ≤ d) (e : a ≤ k*b) :
    A V a b b + discount V k*g ≤ A V a d d := by
  refine grow V ha.le hb hb.le le_rfl hg hd hd ?_
  unfold discount
  linarith only [rate_line V ha hb,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr (rate_le V))]

private structure Rise (s t : ℝ × ℝ) (l g : ℝ) : Prop where
  floor : l ≤ s.1
  side : s.1 ≤ s.2
  arm : s.1 + g ≤ t.1
  full : s.2 + g ≤ t.2

variable {q v : ℝ}

private lemma second_rise (V : Global cap) (hq : 1/4 ≤ q) (hv : q ≤ v) :
    Rise (prefixPrice V q 0) (prefixPrice V v 0) 0.21 (3/32*discount V 0.6*(v-q)) := by
  let g := 3/32 * discount V 0.45 * (v-q)
  have gg : 0 ≤ g := mul_nonneg (mul_nonneg (by norm_num)
    (disc_pos V (by norm_num) (by norm_num)).le) (sub_nonneg.mpr hv)
  have le : 0.21 ≤ arm V q := by
    have u : 2+q ≤ gateValue V q := signed.lower V ![1,2+q,2+q] 1
    unfold arm; linarith [(Projective.range V 15).1]
  have b : arm V q + g ≤ arm V v := by
    have r := symmetric V zero_lt_one (by linarith : 0 < 2+q) (sub_nonneg.mpr hv)
      (d := 2+v) (by linarith) (by linarith : (1:ℝ) ≤ 0.45*(2+q))
    unfold arm gateValue g
    linarith only [r]
  have e : 3/32*discount V 0.6*(v-q) ≤ discount V 0.15*g := by
    have h := disp V (by norm_num : (0:ℝ) ≤ 0.15) (by norm_num : (0:ℝ) ≤ 0.45)
    norm_num at h
    unfold g
    norm_num
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hv)]
  refine ⟨le,signed.lower V ![1/32,arm V q,arm V q] 1,
    (add_le_add le_rfl (e.trans (mul_le_of_le_one_left gg (disc_le V (by norm_num))))).trans b,?_⟩
  exact (add_le_add le_rfl e).trans (symmetric V (by norm_num : (0:ℝ) < 1/32)
    (by linarith : 0 < arm V q) gg b (by linarith))

private lemma advance {n : ℕ} {x l y j H : ℝ} (hx : x = 1/2^(n+3))
    (h : Rise (prefixPrice V q n) (prefixPrice V v n) l (H*discount V j*(v-q)))
    (hv : q ≤ v) (hj : 0 ≤ j) (hj' : j ≤ 1) (hl : 0 < l) (hH : 0 ≤ H)
    (hx' : 0 < x) (hx₁ : x < 1) (hy : 0 ≤ y) (hy' : x^2 ≤ (1-y)*l)
    (hk : 0 ≤ k) (hc : (1-x^2)*x^2/2 ≤ k*((1-x)*l)) :
    Rise (prefixPrice V q (n+1)) (prefixPrice V v (n+1)) ((1-x)*l)
      (((1-x)*(1+x*y/2)*H)*discount V (j+k)*(v-q)) := by
  let a (p : ℝ) := (prefixPrice V p n).1
  let c (p : ℝ) := (prefixPrice V p n).2
  let t (p : ℝ) := (1-x)*(c p+x*A V (x^2) (c p) (a p)/2)
  let g := H*discount V j*(v-q)
  let G := (1-x)*(1+x*y/2)*g
  have hx₀ := sub_pos.mpr hx₁
  have hg : 0 ≤ g := mul_nonneg (mul_nonneg hH (disc_pos V hj hj').le) (sub_nonneg.mpr hv)
  have hG : 0 ≤ G := by unfold G; positivity
  have la : l ≤ a q := h.floor
  have ac : a q ≤ c q := h.side
  have p := hl.trans_le la
  have r := p.trans_le ac
  have b : c q ≤ A V (x^2) (c q) (a q) := signed.lower V ![x^2,c q,a q] 1
  have lt : (1-x)*l ≤ t q := by
    unfold t
    exact mul_le_mul_of_nonneg_left ((la.trans ac).trans (le_add_of_nonneg_right
      (by have := r.trans_le b; positivity))) hx₀.le
  have e : 0 ≤ 1-y := nonneg_of_mul_nonneg_left ((sq_nonneg x).trans hy') hl
  have earlier := grow V (sq_nonneg x) r p.le ac hg (d := c v) (e := a v)
    h.full h.arm (r := y) (by linarith only [b,hy',mul_le_mul_of_nonneg_left (la.trans ac) e])
  have arm : t q + G ≤ t v := by
    have m : c q + g ≤ c v := h.full
    unfold t G
    linarith only [mul_le_mul_of_nonneg_left m hx₀.le,
      mul_le_mul_of_nonneg_left earlier (mul_nonneg hx₀.le hx'.le)]
  let d := (1-x^2)*x^2/2
  have hd : 0 < d := by unfold d; have : 0 < 1-x^2 := by nlinarith
                        positivity
  have cmp := symmetric V hd ((mul_pos hx₀ hl).trans_le lt) hG arm
    (hc.trans (mul_le_mul_of_nonneg_left lt hk))
  have z : (1-x)*(1+x*y/2)*H*discount V (j+k)*(v-q) ≤ discount V k*G := by
    have q' := mul_le_mul_of_nonneg_left (disp V hk hj)
      (by positivity : 0 ≤ (1-x)*(1+x*y/2)*H*(v-q))
    unfold G g; linarith only [q']
  rw [prefixPrice,prefixPrice,← hx]
  refine ⟨lt,?_,(add_le_add le_rfl (z.trans (mul_le_of_le_one_left hG (disc_le V hk)))).trans arm,?_⟩
  · exact (signed.lower V ![d,t q,t q] 1).trans (le_add_of_nonneg_right (by positivity))
  · change A V d (t q) (t q) + x^4/2 + _ ≤ A V d (t v) (t v) + x^4/2
    linarith only [cmp,z]

def shortBonus (V : Global cap) := 0.084 * (0.34 + 0.66 * rate V)

def blendBonus (V : Global cap) := 0.08379 * (0.34 + 0.66 * rate V)

private theorem common_gain (V : Global cap) (hq : 1/4 ≤ q) (hv : q ≤ v) :
    score V q + shortBonus V * (v-q) ≤ score V v ∧
    blend V q + blendBonus V * (v-q) ≤ blend V v := by
  have f := second_rise V hq hv
  have u := advance (k := 0.045) (y := 0.92) (x := 1/8) (by norm_num) f hv
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r := advance (k := 0.015) (y := 0.97) (x := 1/16) (by norm_num) u hv
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have p := mul_nonneg (disc_pos V (by norm_num : (0:ℝ) ≤ 0.66) (by norm_num)).le (sub_nonneg.mpr hv)
  have e := r.arm
  have a := r.full
  unfold score shortBonus blend blendBonus
  have c := u.full
  have pos := mul_nonneg (sub_nonneg.mpr (rate_le V)) (sub_nonneg.mpr hv)
  unfold discount at e a c p
  constructor <;> linarith only [e,a,c,p,pos]

theorem score_gain (V : Global cap) (hq : 1/4 ≤ q) (hv : q ≤ v) :
    score V q + shortBonus V * (v-q) ≤ score V v :=
  (common_gain V hq hv).1

theorem blend_gain (V : Global cap) (hq : 1/4 ≤ q) (hv : q ≤ v) :
    blend V q + blendBonus V * (v-q) ≤ blend V v :=
  (common_gain V hq hv).2

def lowPrice (V : Global cap) (v : ℝ) (n : ℕ) :=
  A V ((1/2^(n+3))^2) (prefixPrice V v n).2 (prefixPrice V v n).1

/-- A change of the entry price reaches a two-row selector through
both inputs of the signed comparison. -/
private lemma low_rise {n : ℕ} {l y : ℝ}
    (h : Rise (prefixPrice V q n) (prefixPrice V v n) l g)
    (hl : 0 < l) (hg : 0 ≤ g) (hy : y ≤ 1) (hx : (1/2^(n+3))^2 ≤ (1-y)*l) :
    lowPrice V q n + y*g ≤ lowPrice V v n := by
  let x : ℝ := 1/2^(n+3)
  let a := (prefixPrice V q n).1
  let c := (prefixPrice V q n).2
  have hc : l ≤ c := h.floor.trans h.side
  have base : c ≤ A V (x^2) c a := signed.lower V ![x^2,c,a] 1
  exact grow V (sq_nonneg x) (hl.trans_le hc) (hl.le.trans h.floor) h.side hg h.full h.arm
    (by unfold x at base; linarith only [base,hx,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hy)])

def lowGain₂ (V : Global cap) := 0.92 * (3/32*discount V 0.6)
def lowGain₃ (V : Global cap) := 0.97 * ((1-1/8)*(1+1/8*0.92/2)*(3/32)*discount V 0.645)

lemma low_gains (V : Global cap) (hq : 1/4 ≤ q) (hv : q ≤ v) :
    lowPrice V q 0 + lowGain₂ V*(v-q) ≤ lowPrice V v 0 ∧
    lowPrice V q 1 + lowGain₃ V*(v-q) ≤ lowPrice V v 1 := by
  have f := second_rise V hq hv
  have u := advance (k := 0.045) (y := 0.92) (x := 1/8) (by norm_num) f hv
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (0.6:ℝ)+0.045=0.645 by norm_num] at u
  have hv' := sub_nonneg.mpr hv
  have a := disc_pos V (by norm_num : (0:ℝ) ≤ 0.6) (by norm_num)
  have b := disc_pos V (by norm_num : (0:ℝ) ≤ 0.645) (by norm_num)
  unfold lowGain₂ lowGain₃
  rw [mul_assoc (0.92:ℝ),mul_assoc (0.97:ℝ)]
  exact ⟨low_rise f (by norm_num) (by positivity) (by norm_num) (by norm_num),
    low_rise u (by norm_num) (by apply mul_nonneg _ hv'; exact mul_nonneg (by norm_num) b.le)
      (by norm_num) (by norm_num)⟩

/-- Margin in the active price from an additional amount in both arms. -/
lemma prefix_shift {n : ℕ} {j : ℝ} (hg : 0 ≤ g)
    (ht : 0 < (prefixPrice V q (n+1)).1)
    (he : (1-(1/2^(n+3))^2)*(1/2^(n+3))^2/2 ≤ j*(prefixPrice V q (n+1)).1) :
    let x : ℝ := 1/2^(n+3)
    let u := (prefixPrice V q (n+1)).1 + g
    (prefixPrice V q (n+1)).2 + discount V j * g ≤
      A V ((1-x^2)*x^2/2) u u + (1-(1-x^2))*x^2/2 := by
  intro x u
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega))
  have ha : 0 < (1-x^2)*x^2/2 := by have : 0 < 1-x^2 := by nlinarith
                                    positivity
  have f := symmetric V ha ht hg (d := u) le_rfl he
  have e : (prefixPrice V q (n+1)).2 =
      A V ((1-x^2)*x^2/2) (prefixPrice V q (n+1)).1 (prefixPrice V q (n+1)).1 + x^4/2 := by
    rw [prefixPrice]
  rw [e]
  linarith only [f]

end Shannon.Axial.Wave
