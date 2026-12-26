module

public import Shannon.CapQuadratic
public import Shannon.CapFullDef

@[expose] public section

/-!
# The rare-letter coefficient at a fixed valuation

Choose between the axis and the paid ordered support. A product of
eight equal factors gives the upper bound on the coefficient. For
smaller letters use the nearest-integer argument of CapQuadratic.
-/
noncomputable section
namespace Shannon.CapFull
open Tensor Target

variable {V : Global cap} {h x : ℝ → ℝ} {η : ℝ}

def rate (η p H : ℝ) :=
  η * (p/Real.exp 1) * Real.exp ((Real.log (capacity C3) + H * Real.log 2 - Real.log 3)/p)

lemma rate_pos {p : ℝ} (hη : 0 < η) (hp : 0 < p) (H : ℝ) : 0 < rate η p H := by
  unfold rate
  positivity

private lemma gc : 0 < capacity C3 :=
  zero_lt_one.trans_le (one_le_capacity C3_diag)

lemma rate_log {p : ℝ} (hη : 0 < η) (hp : 0 < p) (H : ℝ) :
    Real.log (rate η p H) = Real.log η + (Real.log p - 1) +
      (Real.log (capacity C3) + H * Real.log 2 - Real.log 3)/p := by
  unfold rate
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
    Real.log_mul hη.ne' (by positivity),Real.log_div hp.ne' (by positivity),Real.log_exp]

lemma rate_test (M : MinProfile (Binary.s V) h x) (hη : 0 < η)
    (L : CapShell.Layers V η) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ProductBound p (rate η p (h p)*t) (K V (1/2) (1/2) t) := by
  intro n hn
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have le := L (fun _ : Fin n => t) (fun _ => ht.le)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.prod_const] at le
  have hs : η*(n*t) ≤ S V (η*(n*t)) 1 := ordered.lower V ![η*(n*t),1] 0
  have hws : 0 < S V (η*(n*t)) 1 := lt_of_lt_of_le (by positivity) hs
  have H := Real.log_le_log (mul_pos (div_pos gc (by norm_num)) hws) le
  rw [Real.log_mul (by have := gc; positivity) hws.ne',Real.log_div gc.ne'
    (by norm_num),Real.log_pow] at H
  have G : h p * Real.log 2 + p * Real.log (η*(n*t)) ≤ Real.log (S V (η*(n*t)) 1) := by
    rcases hp'.eq_or_lt with e|e
    · rw [e,M.one,zero_mul,zero_add,one_mul]
      exact Real.log_le_log (by positivity) hs
    have g := M.minimum p ⟨hp,e⟩ (η*(n*t)) (by positivity)
    rw [← Target.section_one] at g
    simp only [rightBound,← mul_div_assoc] at g
    field_simp [Real.log_pos (by norm_num : (1:ℝ) < 2)] at g
    simpa only [mul_assoc] using g
  have hp₁ := rate_pos hη hp (h p)
  rw [Real.log_mul hη.ne' (by positivity),Real.log_mul hn'.ne' ht.ne'] at G
  rw [Real.log_div (by positivity) hp.ne',Real.log_mul hn'.ne' (by positivity),
    Real.log_mul hp₁.ne' ht.ne',rate_log hη hp]
  have eq := mul_div_cancel₀ (Real.log (capacity C3)+h p*Real.log 2-Real.log 3) hp.ne'
  linarith only [eq,G,H]

lemma scaleK (V : Global cap) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    K V (r/2) (r/2) (r*t) = r*K V (1/2) (1/2) t := by
  rw [K,K,← ternary.scale V _ hr]
  congr 1
  funext j
  fin_cases j <;> simp <;> ring

private lemma Qhalf (V : Global cap) :
    K V (1/2) (1/2) (1/2) = capacity C3/2 := by
  have g : K V 1 1 1 = capacity C3 := by
    rw [K,ternary.eq V ⟨0,by norm_num⟩]
    exact exact_cap V
  have h := scaleK V (r := 2) (by norm_num) (1/2)
  norm_num at h
  linarith

lemma rate_small {p k : ℝ} (hp : 0.925 ≤ p) (hp' : p ≤ 1)
    (hi : capacity C3 ≤ 2.24222)
    (test : ProductBound p (k*(1/2)) (K V (1/2) (1/2) (1/2))) :
    k ≤ 0.25 := by
  by_contra! hk
  have hp₀ : 0 < p := by linarith
  have hs := test 8 (by decide)
  rw [Qhalf,Nat.cast_ofNat] at hs
  have he : 1 ≤ 8*(k*(1/2))/p := (le_div_iff₀ hp₀).mpr (by linarith)
  have hl : Real.log (capacity C3/2) < 0.1156 := by
    rw [Real.log_lt_iff_lt_exp (by have := gc; positivity)]
    have hd := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.1156) 4
    norm_num [Finset.sum_range_succ,Nat.factorial] at hd
    linarith
  linarith only [hp,hs,hl,mul_nonneg hp₀.le (Real.log_nonneg he)]

/-- The capset relation is invariant under exchanging the first two letters. -/
private lemma exchange (V : Global cap) (a b c : ℝ) : K V b a c ≤ K V a b c := by
  let swap : Fin 3 → Fin 3 := ![1,0,2]
  have perm : ∀ i, ![a,b,c] (swap i) = ![b,a,c] i := by
    intro i
    fin_cases i <;> rfl
  by_cases h : ∃ i, 0 < ![b,a,c] i
  · have h' : ∃ i, 0 < ![a,b,c] i := by
      obtain ⟨i,hi⟩ := h
      exact ⟨swap i, by rw [perm]; exact hi⟩
    rw [K,K,ternary.eq V h,ternary.eq V h']
    exact V.transport _ _ ⟨swap,
      show ∀ i j k, C3 (swap i) (swap j) (swap k) → C3 i j k by
        unfold swap C3; decide, fun i => congrArg Real.toNNReal (perm i)⟩
  · rw [K,Model.price,dite_eq_right h]
    exact ternary.nonneg V _

/-- Average the selector with the copy that exchanges its two large letters.
Pad both letters up to 1.7 b, charging the padding at its full weight. -/
lemma small_transfer (V : Global cap) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ 0.7*b) :
    K V (1.7*b) (1.7*b) (b/20) ≤ 2*K V a b (b/40) + 2*(0.7*b-a) := by
  have hb : 0 ≤ b := by linarith
  have hd : 0 ≤ 0.7*b-a := by linarith
  have h₁ : K V (a+b) (a+b) (b/20) ≤ K V a b (b/40) + K V b a (b/40) := by
    apply ternary.combine V
    · intro j
      fin_cases j <;> simp [ha,hb]
      positivity
    · intro j
      fin_cases j <;> simp [ha,hb]
      positivity
    intro j
    fin_cases j <;> simp <;> linarith
  have h₂ : K V (1.7*b) (1.7*b) (b/20) ≤
      K V (a+b) (a+b) (b/20) + K V (0.7*b-a) (0.7*b-a) 0 := by
    apply ternary.combine V
    · intro j
      fin_cases j <;> simp <;> positivity
    · intro j
      fin_cases j <;> simp <;> linarith
    intro j
    fin_cases j <;> simp <;> linarith
  linarith only [h₁,h₂,exchange V a b (b/40),K_upper V _ _ 0 hd hd le_rfl]

/-- All three lower estimates use the same coefficient k. -/
structure Gains (V : Global cap) (k : ℝ) : Prop where
  box : k ∈ Set.Icc (0.0956:ℝ) 0.25
  two : 8+2*1.011999078*k ≤ K V 4 4 2
  middle : ∀ w : ℝ, 1 ≤ w → w ≤ 2 → 8+1.005999539*k*w ≤ K V 4 4 w
  small : ∀ a b : ℝ, 0 ≤ a → a ≤ 0.7*b → a+b+1.000705828*k*(b/40) ≤ K V a b (b/40)


private theorem gains {p k : ℝ} (hp : 0.926 ≤ p) (hk : 0.096185 ≤ k) (hk' : k ≤ 0.25)
    (test : ∀ {t}, 0 < t → ProductBound p (k*t) (K V (1/2) (1/2) t)) : Gains V k := by
  have hQ (t : ℝ) : 0 < K V (1/2) (1/2) t :=
    (by norm_num : (0:ℝ) < 2*(1/2)).trans_le (K_lower V _ _ (by norm_num))
  have hk₀ : 0 < k := by linarith
  refine ⟨⟨by linarith,hk'⟩,?_,?_,?_⟩
  · have h := (tip hp (by positivity) (by linarith) (hQ (1/4))
      (test (by norm_num))).1 (by linarith)
    have e := scaleK V (r := 8) (by norm_num) (1/4)
    norm_num at e
    linarith
  · intro w hw hw'
    have ht : 0 < w/8 := by linarith
    have h := (tip hp (by positivity) (by nlinarith) (hQ (w/8))
      (test ht)).2.1 (by nlinarith)
    have e := scaleK V (r := 8) (by norm_num) (w/8)
    rw [show (8:ℝ)/2 = 4 by norm_num,show 8*(w/8) = w by ring] at e
    linarith
  · intro a b ha hab
    have hb : 0 ≤ b := by linarith
    have h := (tip hp (by positivity) (by linarith) (hQ (1/68))
      (test (by norm_num))).2.2 (by linarith)
    have e := scaleK V (r := 3.4*b) (by positivity) (1/68)
    rw [show 3.4*b/2 = 1.7*b by ring,show 3.4*b*(1/68) = b/20 by ring] at e
    linarith only [small_transfer V ha hab,e,mul_le_mul_of_nonneg_left h hb]

private lemma rare_of_rate {k : ℝ} (hη : 0 < η)
    (hk : rate η (Ledger.freq 926293859649) (h (Ledger.freq 926293859649)) ≤ k) :
    Rare k η h := by
  let p := Ledger.freq 926293859649
  have hp : 0 < p := by norm_num [p,Ledger.freq]
  have h₁ := Real.log_le_log (rate_pos hη hp (h p)) hk
  rw [rate_log hη hp] at h₁
  have h₂ : 1 ≤ Real.log 2.7182818286 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have h₃ : Real.log (p/2.7182818286) ≤ Real.log p-1 := by
    rw [Real.log_div hp.ne' (by norm_num)]
    linarith
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  change rightBound η + rightBound (p/2.7182818286) +
    (rightBound (capacity C3) + h p - rightBound 3)/p ≤ rightBound k
  unfold rightBound
  field_simp
  field_simp at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_right h₃ hp.le]

theorem gain_exists (M : MinProfile (Binary.s V) h x) (hη : 0.350437 ≤ η)
    (lo : 2.23828 ≤ capacity C3) (hi : capacity C3 ≤ 2.24222) (L : CapShell.Layers V η) :
    ∃ k, Gains V k ∧ Rare k η h := by
  let p := Ledger.freq 926293859649
  have hp : 0.926 ≤ p ∧ p ≤ 1 := by norm_num [p,Ledger.freq]
  let k := max (rate η 1 (h 1)) (rate η p (h p))
  have hη' : 0 < η := by linarith
  have hk : 0.096185 ≤ k := by
    refine le_trans ?_ (le_max_left _ _)
    rw [M.one,rate,zero_mul,add_zero,div_one,
      ← Real.log_div gc.ne' (by norm_num),Real.exp_log (by have := gc; positivity)]
    rw [← mul_div_assoc η (1:ℝ),mul_one,div_mul_div_comm,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul hη lo (by norm_num) hη'.le,Real.exp_one_lt_d9]
  refine ⟨k,?_,rare_of_rate hη' (le_max_right _ _)⟩
  obtain ⟨q,hq,hq',eq⟩ : ∃ q, 0.926 ≤ q ∧ q ≤ 1 ∧ k = rate η q (h q) := by
    rcases le_total (rate η p (h p)) (rate η 1 (h 1)) with e|e
    · exact ⟨1,by norm_num,le_rfl,max_eq_left e⟩
    exact ⟨p,hp.1,hp.2,max_eq_right e⟩
  have test : ∀ {t : ℝ}, 0 < t → ProductBound q (k*t) (K V (1/2) (1/2) t) := by
    intro t ht
    rw [eq]
    exact rate_test M hη' L (by linarith) hq' ht
  exact gains hq hk (rate_small (by linarith : 0.925 ≤ q) hq' hi (test (by norm_num))) test

end Shannon.CapFull
