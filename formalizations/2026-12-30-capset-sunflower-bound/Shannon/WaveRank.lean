module

public import Shannon.WaveSelector
public import Shannon.AxialRank
public import Shannon.ProjectiveTower

@[expose] public section

/-!
# Iterating the two-row selection

Keep the full signed prices at the first four ranks and a common
supporting contact for the remaining selections. Each active estimate
and its selection share the same lower arm price. We store the active
estimate and the difference. At rank twelve the coefficients are
rounded down to eleven decimal places.
-/

noncomputable section
namespace Shannon.Axial.Wave
open Tensor Target Layer Layer.Active Flags

variable {V : Global cap} {q : ℝ} {u : Contact V}

/-- At rank two the low branch keeps every upper and uses the
projective bound in dimension seventeen. -/
def arm (V : Global cap) (q : ℝ) :=
  3/4 * (gateValue V q/8 + Projective.fraction V 15/8)

def second (V : Global cap) (q : ℝ) :=
  A V (1/32) (arm V q) (arm V q)

/-- The arm and active price at rank `n+2`. In the low branch
the selector accepts uppers on which at least one row is nonzero. -/
def prefixPrice (V : Global cap) (q : ℝ) : ℕ → ℝ × ℝ
  | 0 => (arm V q,second V q)
  | n+1 =>
    let x : ℝ := 1/2^(n+3)
    let (a,c) := prefixPrice V q n
    let t := (1-x)*(c+x*A V (x^2) c a/2)
    (t,A V ((1-x^2)*x^2/2) t t + x^4/2)

/-- The combination in which both prices enter rank five. -/
def score (V : Global cap) (q : ℝ) :=
  (prefixPrice V q 2).2 + 9/3241 * (prefixPrice V q 2).1

def retained (r z t : ℝ) :=
  0.00000050022 + 0.00064100282*r + 0.96575285792*z + 0.00000300278*t

private lemma arm_bounds (V : Global cap) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 < arm V q ∧ arm V q ≤ 0.43 := by
  obtain ⟨hl,hu⟩ := gate_bounds V hq hq'
  unfold arm
  constructor <;> linarith [Projective.range V 15]

private lemma second_bounds (V : Global cap) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 < second V q ∧ second V q ≤ 0.47 := by
  obtain ⟨hl,hu⟩ := arm_bounds V hq hq'
  unfold second
  have a := signed.lower V ![1/32,arm V q,arm V q] 0
  change 1/32 ≤ A V _ _ _ at a
  constructor <;> linarith [Layer.pair_le V (by norm_num : (0:ℝ) < 1/32) hl]

private lemma prefix_bounds (V : Global cap) (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) :
    let (a,c) := prefixPrice V q n
    0.03/2^n ≤ a ∧ a ≤ c ∧ c ≤ 0.47 := by
  induction n with
  | zero =>
    have e := gate_bounds V hq hq'
    have w : arm V q ≤ second V q :=
      signed.lower V ![1/32,arm V q,arm V q] 1
    dsimp [prefixPrice]
    exact ⟨by unfold arm; norm_num; linarith [Projective.range V 15],w,(second_bounds V hq hq').2⟩
  | succ n h =>
    rw [prefixPrice]
    dsimp only at *
    let a := (prefixPrice V q n).1
    let c := (prefixPrice V q n).2
    let x : ℝ := 1/2^(n+3)
    have hx : 0 < x := by unfold x; positivity
    have hx' : x ≤ 1/8 := by
      apply one_div_le_one_div_of_le (by norm_num)
      exact le_trans (by norm_num : (8:ℝ) ≤ 2^3) (pow_le_pow_right₀ (by norm_num) (by omega))
    change 0.03/2^n ≤ a ∧ a ≤ c ∧ c ≤ 0.47 at h
    have ha : 0 < a := lt_of_lt_of_le (by positivity) h.1
    have hc := ha.trans_le h.2.1
    let u := A V (x^2) c a
    have hu : c ≤ u := signed.lower V ![x^2,c,a] 1
    have hi : u ≤ 0.5 := by
      have g := (A_mono V (x^2) c a c c (by positivity) hc.le ha.le le_rfl h.2.1).trans
        (Layer.pair_le V (by positivity) hc)
      change u ≤ _ at g
      nlinarith
    let t := (1-x)*(c+x*u/2)
    have ht : 0.03/2^(n+1) ≤ t := by
      rw [pow_succ,← div_div]
      have h₀ : 0.03 / 2^n ≤ c := h.1.trans h.2.1
      replace h₀ := mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 1/2)
      unfold t
      apply le_trans _ (show (1/2)*c ≤ _ by gcongr <;> linarith [mul_pos hx (hc.trans_le hu)])
      linarith
    have hb : t ≤ (1-x)*(0.47+x*0.5/2) := by
      unfold t
      gcongr <;> linarith
    let m := (1-x^2)*x^2/2
    have hm : 0 < m := by
      have : 0 < 1-x^2 := by nlinarith
      unfold m; positivity
    change 0.03/2^(n+1) ≤ t ∧ t ≤ A V m t t + x^4/2 ∧ A V m t t + x^4/2 ≤ 0.47
    refine ⟨ht,?_,?_⟩
    · have h₀ : t ≤ A V m t t := signed.lower V ![m,t,t] 1
      linarith [pow_nonneg hx.le 4]
    · have h₀ := Layer.pair_le V hm (lt_of_lt_of_le (by positivity) ht)
      unfold m at *
      nlinarith

theorem score_bounds (V : Global cap) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    1/1000 ≤ score V q ∧ score V q ≤ 0.48 := by
  have h := prefix_bounds V hq hq' 2
  dsimp only at h
  unfold score
  constructor <;> linarith

private def credit (r x : ℝ) := r*((1-x^2)*x^2/2) + x^4/2

private def gain (a r z t : ℝ) : ℕ → ℝ
  | 0 => 0.18 * (a+t/1024-z)
  | n+1 =>
    let x : ℝ := 1/2^(n+5)
    0.18 * (t*x^2/4 - credit r x)

private def fraction (a r z t : ℝ) : ℕ → ℝ
  | 0 => z
  | n+1 =>
    let x : ℝ := 1/2^(n+5)
    let g := fraction a r z t n
    (1-x)*((1+x/2)*g+x*gain a r z t n/2) + credit r x

private structure State (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (V : Global cap) (d : ℕ) (g v : ℝ) : Prop where
  pos : 0 < g
  sel_pos : 0 < v
  active : Bound E V d g
  chosen : Valued (E := E) V d Active.Wave.either v

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
    {γ : Type} [Fintype γ] [Nonempty γ] {σ : γ → Space E → Prop}
    {d : ℕ} {g v r : ℝ}

private lemma make (hu : u.p = 0.82) (hg : Bound E V d g) (hv : Valued V d σ v)
    (hr : Bound E V (d+1) r) (hpos : 0 < r)
    (ht : 0 < (1-1/2^(d+1))*(g+(1/2^(d+1))*v/2)) :
    let x : ℝ := 1/2^(d+1)
    let t := (1-x)*(g+x*v/2)
    State E V (d+1) r (0.82*r+0.18*(t+u.v*x^2/4)) := by
  intro x t
  have hp := u.vp
  have hx : 0 < x := by unfold x; positivity
  change 0 < t at ht
  refine ⟨hpos, by positivity, hr, (Active.Wave.selected hg hv hr).weaken ?_⟩
  have h := ((Line.start V).step u).2 (show 0 < x^2/4 by positivity) hpos ht
  rw [hu,abs_of_nonpos (by norm_num)] at h
  change _ ≤ A V (x^2/4) r t
  linarith only [h]

private lemma step (hu : u.p = 0.82) (h : State E V d g v) :
    let x : ℝ := 1/2^(d+1)
    let t := (1-x)*(g+x*v/2)
    let r := t + credit (rate V) x
    State E V (d+1) r (r+0.18*(u.v*x^2/4-credit (rate V) x)) := by
  intro x t r
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega))
  have hx₁ : 0 < 1-x := sub_pos.mpr hx'
  have hx₂ : 0 < 1-x^2 := by nlinarith
  have ht : 0 < t := by
    have := h.pos
    have := h.sel_pos
    unfold t
    positivity
  have hr : 0 < r := by
    have : 0 < rate V := lt_of_lt_of_le (by norm_num) (rate_lower V)
    unfold r credit
    positivity
  have bound : Bound E V (d+1) r := by
    refine (reduce h.active (Active.Wave.marginal E d) h.chosen).weaken ?_
    change t + credit (rate V) x ≤ A V ((1-x^2)*x^2/2) t t + (1-(1-x^2))*x^2/2
    unfold credit
    linarith only [rate_line V (show 0 < (1-x^2)*x^2/2 by positivity) ht]
  rw [show r+0.18*(u.v*x^2/4-credit (rate V) x) = 0.82*r+0.18*(t+u.v*x^2/4)
    by unfold r; ring]
  exact make hu h.active h.chosen bound hr ht

private lemma prefix_valid (hp : PointBound V q)
    (ι : Type) [Fintype ι] (n : ℕ) :
    let r := prefixPrice V q n
    let x : ℝ := 1/2^(n+3)
    Bound (ι → F) V (n+2) r.2 ∧
    Valued (E := ι → F) V (n+2) Active.Wave.either (A V (x^2) r.2 r.1) := by
  induction n with
  | zero =>
    have h : Bound (ι → F) V 1 (gateValue V q/8) := by
      refine (first ι hp).weaken ?_
      have e : A V 12 (24+12*q) (24+12*q) = 12 * gateValue V q := by
        rw [gateValue,A,A,← signed.scale V _ (by norm_num : (0:ℝ) ≤ 12)]
        congr 1
        funext i
        fin_cases i <;> simp <;> ring
      rw [activePrice,e]; linarith
    have w := Projective.full V 15 ι
    have h₂ : Bound (ι → F) V 2 (second V q) := by
      have p : Marginal (E := ι → F) (γ := Unit) 1 (fun _ _ => True) 1 := by
        intro U _; simp [ind]
      have b := reduce h p w
      dsimp only at b
      simp only [sub_self,zero_mul,zero_div,add_zero] at b
      convert b using 1
      unfold second arm
      congr 1 <;> ring
    refine ⟨h₂,?_⟩
    have a := Active.Wave.selected h w h₂
    dsimp only [prefixPrice] at *
    convert a using 1
    unfold arm
    congr 1 <;> ring
  | succ n ih =>
    obtain ⟨h,v⟩ := ih
    have b := reduce h (Active.Wave.marginal (ι → F) (n+2)) v
    have e : Bound (ι → F) V (n+1+2) (prefixPrice V q (n+1)).2 := by
      rw [prefixPrice]
      dsimp only at *
      convert b using 1
      ring
    refine ⟨e,?_⟩
    have w := Active.Wave.selected h v e
    rw [prefixPrice] at w ⊢
    dsimp only at w ⊢
    convert w using 1
    rw [pow_succ]
    congr 1; ring

private lemma iterate (hu : u.p = 0.82) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hp : PointBound V q) (ι : Type) [Fintype ι] (n : ℕ) :
    let r := prefixPrice V q 2
    let f := fraction r.1 (rate V) r.2 u.v n
    State (ι → F) V (n+4) f (f+gain r.1 (rate V) r.2 u.v n) := by
  induction n with
  | zero =>
    obtain ⟨g,s⟩ := prefix_valid hp ι 2
    have h := prefix_bounds V hq hq' 2
    dsimp only at h
    let a := (prefixPrice V q 2).1
    let c := (prefixPrice V q 2).2
    have ha : 0 < a := by unfold a; norm_num at h; linarith
    have hc : 0 < c := ha.trans_le h.2.1
    have ht := u.vp
    change Valued (E := ι → F) V 4 Active.Wave.either (A V ((1/2^5)^2) c a) at s
    dsimp only [fraction,gain]
    refine ⟨hc,?_,g,s.weaken ?_⟩
    · change 0 < c+0.18*(a+u.v/1024-c)
      linarith
    · have e := ((Line.start V).step u).2 (show (0:ℝ) < (1/2^5)^2 by norm_num) hc ha
      rw [hu,abs_of_nonpos (by norm_num)] at e
      change c+0.18*(a+u.v/1024-c) ≤ A V ((1/2^5)^2) c a
      linarith only [e]
  | succ n ih =>
    have h := step hu ih
    let x : ℝ := 1/2^(n+5)
    have e (g v : ℝ) : g+x*(g+v)/2 = (1+x/2)*g+x*v/2 := by ring
    dsimp only at h
    rw [e] at h
    exact h

theorem retained_pos (u : Contact V) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 < retained (rate V) (score V q) u.v := by
  unfold retained
  linarith [(score_bounds V hq hq').1,rate_lower V,u.vp]

set_option maxHeartbeats 1400000 in
theorem one (hu : u.p = 0.82) (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : PointBound V q) :
    One V (retained (rate V) (score V q) u.v) := by
  refine Active.one (b := 12) (fun ι _ => (iterate hu hq hq' hp ι 8).active)
    (by decide) (retained_pos u hq hq').le ?_ ?_
  · have ht : u.v ≤ 6 := (div_le_iff₀ u.yp).mpr (by linarith [u.py,u.x_le])
    unfold retained
    linarith [rate_le V,(score_bounds V hq hq').2]
  · norm_num [fraction,gain,credit,retained,score]
    have h := prefix_bounds V hq hq' 2
    dsimp only at h
    linarith [rate_lower V,u.vp]

theorem terminal (hu : u.p = 0.82) (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : PointBound V q)
    (n : ℕ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) (hc : 0 < c) :
    (a+b)^n * (capacity C3 / 3 * S V (retained (rate V) (score V q) u.v *
      ((n+1:ℕ) * c)) (a+b)) ≤ K V a b c ^ (n+1) := by
  have e : K V ((a+b)/2) ((a+b)/2) c = (a+b) * K V (1/2) (1/2) (c/(a+b)) := by
    rw [K,K,← ternary.scale V _ hab.le]
    congr 1
    funext i
    fin_cases i <;> simp [mul_div_cancel₀ c hab.ne'] <;> ring
  have p := mixed (one hu hq hq' hp) (fun _ : Fin (n+1) => c/(a+b))
    (fun _ => (div_pos hc hab).le)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.prod_const] at p
  have h := mul_le_mul_of_nonneg_left p (pow_nonneg hab.le (n+1))
  rw [← mul_pow,← e] at h
  refine le_trans ?_ (h.trans (pow_le_pow_left₀ (ternary.nonneg V _) (balance V ha hb hc) _))
  have he := retained_pos u hq hq'
  rw [S_scale V _ _ (by positivity) hab,mul_div_assoc,mul_div_assoc,pow_succ]
  exact le_of_eq (by ring)

end Shannon.Axial.Wave
