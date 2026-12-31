module

public import Shannon.CrossAverage
public import Shannon.WaveOrders

@[expose] public section

/-!
# The homogeneous two-exception bound
-/

noncomputable section
namespace Shannon.Axial.Wave.Two
open Tensor Target Layer Layer.Active Chain.Twin

variable {V : Global cap} {q : ℝ}


open Chain

theorem factor {u : Contact V} (hu : u.p = 0.82) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hp : PointBound V q) (hΓ : capacity C3 ≤ 9/4) :
    Cross.Factor V (slope (retained (rate V) (score V q) u.v)) := by
  intro a b c ha hb hc
  rcases hc.eq_or_lt with h|h
  · have hw (i) : 0 ≤ ![a,b,c] i := by fin_cases i <;> assumption
    have e : (independent (Fin 2)).price V ![a,b] ≤ K V a b c :=
      Tags.map_price V hw Fin.castSucc (by intro i; fin_cases i <;> exact le_rfl) (by
        intro i j k _ _ _
        exact (show ∀ i j k : Fin 2, C3 i.castSucc j.castSucc k.castSucc → i=j ∧ j=k by
          unfold C3; decide) i j k)
    rw [independent_price _ _ (by intro i; fin_cases i <;> assumption)] at e
    simpa [Fin.sum_univ_two,← h] using e
  rcases (add_nonneg ha hb).eq_or_lt with e|e
  · have t : u.v ≤ 6 := (div_le_iff₀ u.yp).mpr (by linarith [u.py,u.x_le])
    have r : retained (rate V) (score V q) u.v ≤ 1/2 := by
      unfold retained
      linarith [rate_le V,(score_bounds V hq hq').2]
    have l : slope (retained (rate V) (score V q) u.v) ≤ 1 := by
      unfold slope
      exact (div_le_iff₀ (by norm_num)).mpr
        ((mul_le_mul hΓ r (retained_pos u hq hq').le (by norm_num)).trans (by norm_num))
    rw [← e,zero_add]
    exact (mul_le_of_le_one_left hc l).trans (ternary.lower V ![a,b,c] 2)
  simpa using tilted 0 hu hq hq' hp ha hb e h

/-- The contact at one half can be inserted into the equal-arm line. -/
lemma half_rate (V : Global cap) : 1/2 ≤ rate V := by
  obtain ⟨u,hu⟩ := Contact.exists_at V (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have h := ((equalArms (W := V) (rate_line V)).step u).le_rate
  rw [hu] at h
  have e : u.y*u.v = u.x := mul_div_cancel₀ _ u.yp.ne'
  have h₁ : u.x ≤ 4*u.y*(1-u.y)*rate V := by
    linarith only [mul_le_mul_of_nonneg_left h u.yp.le,e]
  have h₂ := mul_le_of_le_one_left (show 0 ≤ rate V by linarith [rate_lower V])
    (show 4*u.y*(1-u.y) ≤ 1 by nlinarith [sq_nonneg (1-2*u.y)])
  exact (hu ▸ u.px : 1/2 ≤ u.x).trans (h₁.trans h₂)

private lemma projective_floor (V : Global cap) (n : ℕ) : 11/32 ≤ Projective.fraction V (n+1) := by
  induction n with
  | zero =>
    norm_num [Projective.fraction,Projective.total,Projective.pt]
    linarith [rate_line V zero_lt_one (by norm_num : (0:ℝ) < 5),half_rate V]
  | succ n ih =>
    unfold Projective.fraction at *
    rw [le_div_iff₀ (by positivity)] at ih ⊢
    let b := Projective.total V (n+1)+Projective.pt V (n+1)
    have e : b ≤ A V 1 b b := signed.lower V ![1,b,b] 1
    rw [Projective.total,show n+1+1+2 = n+1+2+1 by omega,pow_succ (2:ℝ) (n+1+2)]
    dsimp only [b] at *
    linarith only [e,ih,(Projective.pt_bounds V (n+1)).1]

private lemma prefix_floor (V : Global cap) {k : ℕ}
    {a : ℝ} (h : a ≤ (prefixPrice V q k).2) (ha : 0 < a) :
    let x : ℝ := 1/2^(k+3)
    (1-x)*(1+x/2)*a + (1-x^2)*x^2/4 + x^4/2 ≤ (prefixPrice V q (k+1)).2 := by
  let z := prefixPrice V q k
  let x : ℝ := 1/2^(k+3)
  let t := (1-x)*(z.2+x*A V (x^2) z.2 z.1/2)
  have p : z.2 ≤ A V (x^2) z.2 z.1 := signed.lower V ![x^2,z.2,z.1] 1
  have hx : 0 < x := by unfold x; positivity
  have h₁ : x < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega))
  have f : (1-x)*(1+x/2)*a ≤ t := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    change a ≤ z.2 at h
    nlinarith only [h,mul_le_mul_of_nonneg_left (h.trans p) hx.le]
  have ht : 0 < t := lt_of_lt_of_le (by have := sub_pos.mpr h₁; positivity) f
  have g : 0 < (1-x^2)*x^2/2 := by have : 0 < 1-x^2 := by nlinarith
                                   positivity
  have l := (mul_le_mul_of_nonneg_right (half_rate V) g.le).trans
    (show rate V*((1-x^2)*x^2/2) ≤ _ from le_sub_iff_add_le.mpr (rate_line V g ht))
  change (1-x)*(1+x/2)*a + (1-x^2)*x^2/4 + x^4/2 ≤ A V ((1-x^2)*x^2/2) t t + x^4/2
  linarith only [l,f]

private lemma blend_floor (V : Global cap) (hq : 1/4 ≤ q) : 0.277 ≤ blend V q := by
  have p := half_rate V
  have g : rate V * 1 + (2+q) ≤ gateValue V q := rate_line V zero_lt_one (by linarith)
  have a : 0.29 ≤ arm V q := by unfold arm; linarith only [g,hq,p,projective_floor V 14]
  have s : 0.305 ≤ (prefixPrice V q 0).2 := by
    change 0.305 ≤ second V q
    unfold second
    linarith only [rate_line V (by norm_num : (0:ℝ)<1/32) (show 0 < arm V q by linarith),a,p]
  have l : 0.287 ≤ (prefixPrice V q 1).2 := by
    refine le_trans ?_ (prefix_floor V s (by norm_num))
    norm_num
  have r : 0.278 ≤ (prefixPrice V q 2).2 := by
    refine le_trans ?_ (prefix_floor V l (by norm_num))
    norm_num
  unfold blend
  linarith only [l,r]

lemma minimum {β : ℝ} (h : PointLine V q β) (d : ℕ) :
    Cross.Minimum V (base V q β d) (dual V q β d) := by
  intro k
  let t := Short.entry q β d k
  have e := Short.entry_bounds h d k
  have l : 0.277 ≤ blend V t := blend_floor V (h.lo.trans e.1)
  have hq : 0 ≤ q := by linarith [h.lo]
  have z : 0 ≤ blend V q :=
    le_trans (by norm_num) (blend_bounds V hq (by linarith [h.hi])).1
  have g : 0 < capacity C3 := zero_lt_one.trans_le (one_le_capacity C3_diag)
  have r : 0 ≤ rate V := by linarith [rate_lower V]
  have b : 0 ≤ bonus V (blend V q) := by unfold bonus; positivity
  refine le_trans ?_ (exact_price V q t (Short.surplus q β d k)).le
  have v : 0 ≤ extraBlend V := le_trans (by positivity) (extra_blend V)
  have a := mul_nonneg v (Short.surplus_pos h d k)
  unfold ordinaryPart
  have u : 0 ≤ 64897/16711680*(Parity.width V)⁻¹*(2*Normal.factor V 6) :=
    by have := Parity.width_pos V; have := Normal.factor_pos V; positivity
  linarith only [l,b,u,a]

set_option maxHeartbeats 1000000 in
theorem extended {u : Contact V} (hu : u.p = 0.82) (w : Contact V) {β : ℝ}
    (h : PointLine V q β) (hΓ : capacity C3 ≤ 9/4)
    (hq : PointBound V q) (d : ℕ)
    (n : ℕ) (hn : 0 < n) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a+b) (hc : 0 < c) :
    let e := retained (rate V) (score V q) u.v
    (a+b)^(n-1) * (capacity C3 / 3 * S V
      (((ordinaryGain V q β d n * ((n+1:ℕ) * c)*Cross.uncut w + markPart V * (a+b)*w.x))*(a+b))
      (Cross.base w*(a+b)^2 + Cross.extra w e (slope e)*(n*(n+1:ℝ)/2*c^2))) ≤
      K V a b c ^ (n+1) := by
  intro η
  have lo : 0 ≤ q := by linarith [h.lo]
  have hi : q ≤ 1 := by linarith [h.hi]
  have he : 0 < η := retained_pos u lo hi
  have hg : 0 < capacity C3 := zero_lt_one.trans_le (one_le_capacity C3_diag)
  have hs : 0 < slope η := by unfold slope; positivity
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

  have p := Cross.constant w (minimum h d) H he.le (rank_bound hu lo hi hq) hs.le (factor hu lo hi hq hΓ)
    (div_pos hc hab).le
  rw [show marksRate V = markPart V by norm_num [marksRate,markPart,payout,Chain.dyad]; ring] at p
  have bound := mul_le_mul_of_nonneg_left p (pow_nonneg hab.le (n+1))
  rw [← mul_pow,← e] at bound
  refine le_trans ?_ (bound.trans (pow_le_pow_left₀ (ternary.nonneg V _) (balance V ha hb hc) _))
  let z := Cross.extra w η (slope η)
  let l := Cross.base w
  let o := bin n (ordinary V D R)
  let m := markPart V
  let t := c/(a+b)
  have eq : S V (((o*((n+1:ℕ)*c)*Cross.uncut w+m*(a+b)*w.x))*(a+b))
        (l*(a+b)^2+z*(n*(n+1:ℝ)/2*c^2)) =
      (a+b)^2 * S V ((o*((n+1:ℕ)*t)*Cross.uncut w+m*w.x)) (l+z*(n*(n+1:ℝ)/2*t^2)) := by
    rw [S,S,← ordered.scale V _ (sq_nonneg _)]
    congr 1
    funext i
    fin_cases i <;> simp [t] <;> field_simp
  have r : S V (((ordinaryGain V q β d n * ((n+1:ℕ) * c)*Cross.uncut w + m * (a+b)*w.x))*(a+b))
        (l*(a+b)^2+z*(n*(n+1:ℝ)/2*c^2)) ≤
      S V (((o*((n+1:ℕ)*c)*Cross.uncut w+m*(a+b)*w.x))*(a+b)) (l*(a+b)^2+z*(n*(n+1:ℝ)/2*c^2)) := by
    have f := mul_le_mul_of_nonneg_right (lower_gain h d n)
      (by positivity : (0:ℝ) ≤ (n+1:ℕ)*c)
    have hp : 0 ≤ o :=
      (bin.const n 0).symm.le.trans (bin.mono _ fun i _ => add_nonneg
        (mul_nonneg (by norm_num) (gain_pos V ((H i).basic 1 le_rfl).pos))
        (mul_nonneg (by norm_num) (gain_pos V (H i).both.pos)))
    have hm : 0 ≤ m := by unfold m markPart; linarith [rate_lower V]
    have hy := w.yp
    have hx := w.xp
    have hl : 0 ≤ Cross.uncut w := by unfold Cross.uncut; positivity
    apply ordered.mono V
    · intro i; fin_cases i
      · change 0 ≤ ((o*((n+1:ℕ)*c)*Cross.uncut w+m*(a+b)*w.x))*(a+b)
        positivity
      · change 0 ≤ l*(a+b)^2+z*(n*(n+1:ℝ)/2*c^2)
        unfold l z Cross.base Cross.extra
        positivity
    · intro i; fin_cases i
      · exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right f hl) le_rfl) hab.le
      · exact le_rfl
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r (by positivity :
    (0:ℝ) ≤ capacity C3/3)) (pow_nonneg hab.le (n-1))).trans ?_
  rw [eq,show (a+b)^(n+1) = (a+b)^(n-1)*(a+b)^2 by rw [← pow_add,show n-1+2 = n+1 by omega]]
  exact le_of_eq (by dsimp only [o,m,z,l,t]; ring)

end Shannon.Axial.Wave.Two
