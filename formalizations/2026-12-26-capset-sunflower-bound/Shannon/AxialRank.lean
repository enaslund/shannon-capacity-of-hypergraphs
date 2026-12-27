module

public import Shannon.SignedLine
public import Shannon.ActiveLayer
public import Shannon.CapPair

@[expose] public section

/-!
# Direct estimates for the ternary terminals

Keep the entire signed value at the first prescribed rank. In the
subsequent ranks the two equal arms allow the common coefficient from
the signed lines. For a given terminal take a product of copies at its
own ratio. We state the result after raising to the product length.
-/

noncomputable section
namespace Shannon.Axial
open Tensor Target

variable (V : Global cap) {q : ℝ}

def gateValue (q : ℝ) := A V 1 (2+q) (2+q)

lemma gate_bounds (hq : 0 ≤ q) (hq' : q ≤ 1) :
    1 ≤ gateValue V q ∧ gateValue V q ≤ 4 :=
  ⟨signed.lower V ![1,2+q,2+q] 0,
   (Layer.pair_le V zero_lt_one (show 0 < 2+q by positivity)).trans (by linarith)⟩

/-- A rational lower estimate obtained by unrolling eleven ranks. -/
def retained (z r : ℝ) := 0.007850106 + 0.029199776*r + 0.091805006*z

private def fraction (z r : ℝ) : ℕ → ℝ
  | 0 => z/8
  | n+1 =>
    let x : ℝ := 1/2^(n+2)
    (1-x)*(1+x/2)*fraction z r n + r*((1-x)*x^2/2) + x^3/2

private theorem keep (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) :
    0 < fraction (gateValue V q) (rate V) n ∧
    fraction (gateValue V q) (rate V) n ≤ Layer.activePrice V q (n+1) := by
  have hr : 0 < rate V := lt_of_lt_of_le (by norm_num) (rate_lower V)
  induction n with
  | zero =>
    have hz := (gate_bounds V hq hq').1
    have e : A V 12 (24+12*q) (24+12*q) = 12 * gateValue V q := by
      rw [gateValue,A,A,← signed.scale V _ (by norm_num : (0:ℝ) ≤ 12)]
      congr 1
      funext i
      fin_cases i <;> simp <;> ring
    rw [Layer.activePrice,fraction,e]
    constructor <;> linarith
  | succ n ih =>
    let x : ℝ := 1/2^(n+2)
    have hx : 0 < x := by unfold x; positivity
    have hx' : 0 < 1-x := sub_pos.mpr
      ((div_lt_one (by positivity)).mpr (one_lt_pow₀ (by norm_num) (by omega)))
    have hy : 0 < (1-x)*(1+x/2) := by positivity
    have h := rate_line V (show 0 < (1-x)*x^2/2 by positivity)
      (mul_pos hy (ih.1.trans_le ih.2))
    rw [Layer.activePrice,fraction]
    change 0 < (1-x)*(1+x/2)*fraction (gateValue V q) (rate V) n +
      rate V*((1-x)*x^2/2) + x^3/2 ∧ _
    constructor
    · have := ih.1
      positivity
    · have h' := mul_le_mul_of_nonneg_left ih.2 hy.le
      unfold x at h h'
      linarith only [h,h']

theorem retained_pos (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 < retained (gateValue V q) (rate V) := by
  unfold retained
  linarith [(gate_bounds V hq hq').1,rate_lower V]

set_option maxHeartbeats 1200000 in
private lemma product (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : Layer.PointBound V q)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    capacity C3 / 3 * S V (retained (gateValue V q) (rate V) * (n * t)) 1 ≤
      K V (1/2) (1/2) t ^ n := by
  obtain ⟨hz,hz'⟩ := gate_bounds V hq hq'
  have e : retained (gateValue V q) (rate V) ≤
      (1-1/2^(11+1))*fraction (gateValue V q) (rate V) 10 := by
    norm_num [fraction,retained]
    linarith only [hz,rate_lower V]
  have u : retained (gateValue V q) (rate V) ≤ 1/2 := by
    unfold retained
    linarith [rate_le V]
  have h := Layer.prescribed V hq hp 11 (by decide) (retained_pos V hq hq').le u
    (e.trans (mul_le_mul_of_nonneg_left (keep V hq hq' 10).2 (by norm_num)))
    (fun _ : Fin n => t) (fun _ => ht.le)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.prod_const] using h

private lemma balance {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) :
    K V ((a+b)/2) ((a+b)/2) c ≤ K V a b c := by
  have h : K V b a c ≤ K V a b c := by
    let f : Fin 3 → Fin 3 := ![1,0,2]
    rw [K,K,ternary.eq V ⟨2,hc⟩,ternary.eq V ⟨2,hc⟩]
    refine V.transport _ _ ⟨f,?_,?_⟩
    · change ∀ i j k : Fin 3, C3 (f i) (f j) (f k) → C3 i j k
      unfold f C3
      decide
    · intro i
      change Fin 3 at i
      fin_cases i <;> rfl
  have h' : K V ((a+b)/2) ((a+b)/2) c ≤ 1/2*K V a b c + 1/2*K V b a c := by
    apply ternary.mix V _ _ (by norm_num) (by norm_num)
    all_goals intro i; fin_cases i <;> simp <;> linarith
  linarith only [h,h']

/-- The exponent is one more than the number of unmodified heavy factors. -/
theorem terminal (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : Layer.PointBound V q)
    (n : ℕ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a+b) (hc : 0 < c) :
    (a+b)^n * (capacity C3 / 3 * S V
      (retained (gateValue V q) (rate V) * ((n+1:ℕ) * c)) (a+b)) ≤ K V a b c ^ (n+1) := by
  have e : K V ((a+b)/2) ((a+b)/2) c = (a+b) * K V (1/2) (1/2) (c/(a+b)) := by
    rw [K,K,← ternary.scale V _ hab.le]
    congr 1
    funext i
    fin_cases i <;> simp [mul_div_cancel₀ c hab.ne'] <;> ring
  have he := retained_pos V hq hq'
  have h := mul_le_mul_of_nonneg_left (product V hq hq' hp (n+1) (div_pos hc hab))
    (pow_nonneg hab.le (n+1))
  rw [← mul_pow,← e] at h
  refine le_trans ?_ (h.trans (pow_le_pow_left₀ (ternary.nonneg V _)
    (balance V ha hb hc) _))
  rw [S_scale V _ _ (by positivity) hab, mul_div_assoc, mul_div_assoc, pow_succ]
  exact le_of_eq (by ring)

end Shannon.Axial
