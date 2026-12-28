module

public import Shannon.WaveSelector
public import Shannon.AxialRank

@[expose] public section

/-!
# Iterating the two-row selection

Keep the full signed prices at the first two ranks and a common
supporting contact for the remaining selections. Each active estimate
and its selection share the same lower arm price. We store the active
estimate and the difference. At rank eleven the coefficients are
rounded down to eleven decimal places.
-/

noncomputable section
namespace Shannon.Axial.Wave
open Tensor Target Layer Layer.Active Flags

variable {V : Global cap} {q : ℝ} {u : Contact V}

/-- The first selection prices the two arms separately. -/
def firstChoice (V : Global cap) (q : ℝ) :=
  A V (1/16) (gateValue V q/8) ((2+q)/8)

def arm (V : Global cap) (q : ℝ) := 3/4 * (gateValue V q/8 + firstChoice V q/8)

def second (V : Global cap) (q : ℝ) :=
  A V (15/512) (arm V q) (arm V q) + 1/512

/-- Combine the two rank-two prices in the proportion used at rank three. -/
def score (V : Global cap) (q : ℝ) := second V q + 9/841 * arm V q

def retained (r z t : ℝ) :=
  0.00012153686 + 0.00968095882*r + 0.86123096898*z + 0.00016695977*t

private lemma arm_bounds (V : Global cap) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 < arm V q ∧ arm V q ≤ 0.43 := by
  obtain ⟨hl,hu⟩ := gate_bounds V hq hq'
  have h : firstChoice V q ≤ A V (1/16) (1/2) (1/2) :=
    A_mono V _ _ _ _ _ (by norm_num) (by linarith) (by linarith)
      (by linarith) (by linarith)
  have g : 0 ≤ firstChoice V q := signed.nonneg V ![_,_,_]
  unfold arm
  constructor <;> linarith [Layer.pair_le V (by norm_num : (0:ℝ) < 1/16)
    (by norm_num : (0:ℝ) < 1/2)]

private lemma second_bounds (V : Global cap) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 < second V q ∧ second V q ≤ 0.47 := by
  obtain ⟨hl,hu⟩ := arm_bounds V hq hq'
  have g : 0 ≤ A V (15/512) (arm V q) (arm V q) := signed.nonneg V ![_,_,_]
  unfold second
  constructor <;> linarith [Layer.pair_le V (by norm_num : (0:ℝ) < 15/512) hl]

theorem score_bounds (V : Global cap) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    1/1000 ≤ score V q ∧ score V q ≤ 0.48 := by
  obtain ⟨hl,hu⟩ := arm_bounds V hq hq'
  have g : 1/512 ≤ second V q :=
    le_add_of_nonneg_left (signed.nonneg V ![_,_,_])
  unfold score
  constructor <;> linarith [(second_bounds V hq hq').2]

lemma second_eq (V : Global cap) (q : ℝ) :
    let h := (512/15)*arm V q
    second V q = 15/512 * A V 1 h h + 1/512 := by
  intro h
  unfold second h
  rw [A,A,← signed.scale V _ (by norm_num : (0:ℝ) ≤ 15/512)]
  congr 2
  funext i
  fin_cases i <;> simp <;> ring

private def credit (r x : ℝ) := r*((1-x^2)*x^2/2) + x^4/2

private def gain (a r z t : ℝ) : ℕ → ℝ
  | 0 => 0.18 * (a+t/64-z)
  | n+1 =>
    let x : ℝ := 1/2^(n+3)
    0.18 * (t*x^2/4 - credit r x)

private def fraction (a r z t : ℝ) : ℕ → ℝ
  | 0 => z
  | n+1 =>
    let x : ℝ := 1/2^(n+3)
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

private lemma iterate (hu : u.p = 0.82) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hp : PointBound V q) (ι : Type) [Fintype ι] (n : ℕ) :
    let f := fraction (arm V q) (rate V) (second V q) u.v n
    State (ι → F) V (n+2) f (f+gain (arm V q) (rate V) (second V q) u.v n) := by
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
    have w : Valued (E := ι → F) V 1 Active.Wave.either (firstChoice V q) := by
      have b := Active.Wave.selected (initial (ι → F) V) (every_point ι hp) h
      dsimp only at b
      convert b using 1
      unfold firstChoice
      congr 1 <;> ring
    have h₂ : Bound (ι → F) V 2 (second V q) := by
      have b := reduce h (Active.Wave.marginal _ 1) w
      dsimp only at b
      convert b using 1
      unfold second arm
      congr 1
      · congr 1 <;> ring
      · ring
    have e := (arm_bounds V hq hq').1
    have g := make hu h w h₂ (second_bounds V hq hq').1 (by unfold arm at e; linarith)
    dsimp only [fraction,gain]
    convert g using 1
    unfold arm
    ring
  | succ n ih =>
    have h := step hu ih
    let x : ℝ := 1/2^(n+3)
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
  refine Active.one (b := 11) (fun ι _ => (iterate hu hq hq' hp ι 9).active)
    (by decide) (retained_pos u hq hq').le ?_ ?_
  · have ht : u.v ≤ 6 := (div_le_iff₀ u.yp).mpr (by linarith [u.py,u.x_le])
    unfold retained
    linarith [rate_le V,(score_bounds V hq hq').2]
  · norm_num [fraction,gain,credit,retained,score]
    linarith only [(arm_bounds V hq hq').1,(second_bounds V hq hq').1,rate_lower V,u.vp]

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
