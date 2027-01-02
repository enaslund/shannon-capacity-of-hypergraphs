module

public import Shannon.Pooled.Scores
public import Shannon.TorusInterval

@[expose] public section

/-!
# Retaining every unused letter after a middle success
-/

namespace Shannon.Probe.Pooled
noncomputable section
open Set MeasureTheory Alphabet Jet intervalIntegral

variable [regime : Policy] {V : Prices}

structure Trial (V : Prices) extends Probe V where
  low : ∀ s x, (s,x) ∈ sets false → 0 < s

namespace Trial
variable (P : Trial V)

def first (V : Prices) : Trial V where
  toProbe := terminal V
  low _ _ h := h.1

def next (R : Rule) (hs : R.e ≤ 0.4) : Trial V where
  toProbe := P.read R.score R.he hs
  low s x h := by
    obtain ⟨r,_,_,ht⟩ := h
    have h₀ := P.low _ _ ht
    exact (show 0 ≤ R.score.f (Tests.v false r) from le_max_left _ _).trans_lt
      (sub_pos.mp h₀)

def accept : Trial V where
  base := P.base
  op := P.op
  pos := P.pos
  sets b := if b then
    P.sets true ∪ (Iio 0 ×ˢ P.base.support) else P.sets false
  opens b := by
    cases b
    · exact P.opens _
    exact (P.opens true).union (isOpen_Iio.prod P.op)
  sub b x hx := by
    cases b
    · exact P.sub false x hx
    exact Or.elim hx (P.sub true x) And.right
  mixed := by
    intro s u t x y z e hx hy hz
    rcases hy with hy|hy
    · exact P.mixed e hx hy hz
    have : u < 0 := hy.1
    linarith [P.low _ _ hx, P.low _ _ hz]
  low := P.low

lemma win {s : ℝ} (h : s < 0) : P.accept.earn true s = 1 := by
  have he : P.accept.part true s = P.accept.base.support := by
    ext x
    exact ⟨fun a => P.accept.sub true _ a,fun a => Or.inr ⟨h,a⟩⟩
  rw [earn,he,V.pay_full]
  exact div_self P.pos.ne'

lemma stay {s : ℝ} (h : 0 ≤ s) : P.accept.earn true s = P.earn true s := by
  have he : P.accept.part true s = P.part true s := by
    ext x
    exact ⟨fun a => Or.resolve_right a (fun ht => h.not_gt ht.1), Or.inl⟩
  rw [earn,he]; rfl

end Trial

namespace Rule
variable (R : Rule) (V : Prices) {u : ℝ}

theorem test (hs : R.e ≤ 0.4) (hu : 2*V.val (interval R.e) ≤ u) (k : ℕ) :
    ∃ P : Trial V,
      (∀ s, R.scores u false k 0 s ≤ u^k*P.earn false s) ∧
      ∀ s, u^k-R.scores u true k 0 s ≤ u^k*P.earn true s := by
  have hp := V.interval_lower R.he.le
  have h₀ : 0 < u := by linarith
  induction k with
  | zero =>
    refine ⟨Trial.first V,fun s => ?_,fun s => ?_⟩
    · by_cases h : 0 < s
      · have he : (terminal V).earn false s = 1 := terminal_earn V (i := false) h
        simp [scores,initial,Trial.first,he,h]
      simpa [scores,initial,h] using ((Trial.first V).bounds false s).1
    by_cases h : 0 ≤ s
    · simpa [scores,initial,h] using ((Trial.first V).bounds true s).1
    have he : (terminal V).earn true s = 1 := by
      simpa [flip] using terminal_earn V (i := true) (x := 1-s) (by simp; linarith)
    simp [scores,initial,Trial.first,he,h]
  | succ k ih =>
    obtain ⟨P,ha,hb⟩ := ih
    let Q := P.next R hs
    have step (b) (s : ℝ) {F : Jet ℝ} (hf : Valid F)
        (hl : ∀ t, F 0 t ≤ u^k*P.earn b t) : R.window b F 0 s ≤ u^(k+1)*Q.earn b s := by
      apply (R.charge_le P.toProbe hs b s (pow_pos h₀ k).le hf hl).trans
      rw [pow_succ,mul_assoc (u^k) u]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hu (Q.bounds _ _).1) (pow_pos h₀ k).le
    refine ⟨Q.accept,fun s => ?_,fun s => ?_⟩
    · simp only [scores,Bool.false_eq_true,ite_false,zero_add]
      exact step false s (R.scores_valid _ _ _) ha
    rcases lt_or_ge s 0 with h|h
    · rw [R.negative _ _ _ h, Q.win h,mul_one,sub_zero]
    rw [Q.stay h]
    have ht := step true s ((Valid.constant (u^k)).sub (R.scores_valid u true k))
      (by intro t; simpa [flat] using hb t)
    rw [R.complement] at ht
    simp only [scores,ite_true,initial,h,pow_zero,mul_one,Nat.factorial_zero,
      Nat.cast_one,div_one]
    linarith only [ht,pow_succ u k]

/-- Every successful prefix keeps the entire unused suffix. -/
theorem criterion {g : ℝ} (hs : R.e ≤ 0.4) {k : ℕ}
    (gap : (R.e+g)*(1+g)^k < R.e*(R.scores (1+g) false k 1 2 -
      R.scores (1+g) true k 1 1)) : 1+g < 2*V.val (interval R.e) := by
  by_contra! hu
  let u := 1+g
  have hp : 0 < u := by unfold u; linarith [V.interval_lower R.he.le]
  obtain ⟨P,ha,hb⟩ := R.test V hs hu k
  have h₁ := R.scores_valid u false k 0
  have h₂ := R.scores_valid u true k 0
  have low := integral_mono_on_of_le_Ioo (μ := volume) (by norm_num : (0:ℝ) ≤ 2)
    (h₁.1 _ _) ((Mix.earn_int P.toProbe false _ _).const_mul (u^k)) (fun s _ => ha s)
  have high := integral_mono_on_of_le_Ioo (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    (intervalIntegrable_const.sub (h₂.1 _ _)) ((Mix.earn_int P.toProbe true _ _).const_mul (u^k))
    (fun s _ => hb s)
  rw [h₁.2,R.at_zero,sub_zero,intervalIntegral.integral_const_mul] at low
  rw [integral_sub intervalIntegrable_const (h₂.1 _ _),intervalIntegral.integral_const,
    smul_eq_mul,sub_zero,one_mul,h₂.2,R.at_zero,sub_zero,intervalIntegral.integral_const_mul] at high
  have h := (P.quotient R.he (by linarith) 1 0).trans hu
  simp only [J,one_mul,add_zero] at h
  change (R.e+g)*u^k < R.e*(R.scores u false k 1 2 - R.scores u true k 1 1) at gap
  linarith only [gap,mul_le_mul_of_nonneg_left h (pow_pos hp k).le,
    mul_le_mul_of_nonneg_left (add_le_add low high) R.he.le]

end Rule

end
end Shannon.Probe.Pooled
