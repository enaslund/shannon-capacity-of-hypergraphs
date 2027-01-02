module

public import Shannon.Fixed.Gap

@[expose] public section

/-! # Weights of exceptional sets -/

namespace Shannon.Dyad
open Finset Real
noncomputable section

abbrev Word (m n : ℕ) := Fin n → Fin m

variable {m n : ℕ}

def mass {ι : Type} (p : ι → ℝ) (w : Fin n → ι) := ∏ i, p (w i)

lemma mass_total (n : ℕ) {ι : Type} [Fintype ι] (p : ι → ℝ) :
    ∑ w : Fin n → ι, mass p w = (∑ i, p i)^n := by
  simpa [mass] using (Fintype.prod_sum (fun (_ : Fin n) (i : ι) => p i)).symm

namespace Peak
variable (P : Peak m)

def low (n : ℕ) := univ.filter (fun a : Word m n => 1 ≤ mass P.W a)

lemma count (n : ℕ) : ((P.low n).card:ℝ) ≤ P.K^n := by
  have h : ∑ i, P.W i = P.K := by simp only [W,← mul_sum,P.total,mul_one]
  calc
    _ = ∑ _ ∈ P.low n, (1:ℝ) := by simp
    _ ≤ ∑ a ∈ P.low n, mass P.W a :=
      sum_le_sum fun _ ha => (mem_filter.mp ha).2
    _ ≤ ∑ a : Word m n, mass P.W a :=
      sum_le_univ_sum_of_nonneg fun _ => prod_nonneg fun _ _ =>
        mul_nonneg P.positive.le (P.nonneg _)
    _ = _ := by rw [mass_total,h]

lemma hit (e : Fin n → Triple m) :
    (fun i => (e i).a) ∈ P.low n ∨ (fun i => (e i).b) ∈ P.low n ∨
      (fun i => (e i).c) ∈ P.low n := by
  have h := one_le_prod₀ (s := univ) (f := fun i => P.W (e i).a * P.W (e i).b * P.W (e i).c)
    (fun i _ => P.weight _)
  simp only [prod_mul_distrib] at h
  have hp (f : Triple m → Fin m) : 0 ≤ ∏ i, P.W (f (e i)) :=
    prod_nonneg fun _ _ => mul_nonneg P.positive.le (P.nonneg _)
  have hm (a : Word m n) : a ∈ P.low n ↔ 1 ≤ ∏ i, P.W (a i) :=
    mem_filter.trans (and_iff_right (mem_univ _))
  simp only [hm]
  by_contra! g
  have a := (mul_le_of_le_one_right (hp Triple.a) g.2.1.le).trans_lt g.1
  exact h.not_gt ((mul_le_of_le_one_right
    (mul_nonneg (hp Triple.a) (hp Triple.b)) g.2.2.le).trans_lt a)

def shifted (R t : ℝ) (i : Fin m) := P.p i * exp (t * (log (P.p i) + log R))

lemma mass_estimate {R t : ℝ} (hr : 0 < R) (ht : 0 < t) (w : Word m n) :
    mass P.p w ≤ (R^n)⁻¹ + mass (P.shifted R t) w := by
  have hw : 0 < mass P.p w := prod_pos fun _ _ => P.pos _
  have hv : 0 < mass (P.shifted R t) w :=
    prod_pos fun _ _ => mul_pos (P.pos _) (exp_pos _)
  rcases le_total (mass P.p w) (R^n)⁻¹ with h|h
  · exact h.trans (le_add_of_nonneg_right hv.le)
  apply le_add_of_nonneg_of_le (by positivity)
  have hl := log_le_log (by positivity) h
  rw [log_inv,log_pow,mass,log_prod (fun _ _ => (P.pos _).ne')] at hl
  simp only [mass,shifted,prod_mul_distrib,← exp_sum,← mul_sum,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_mul_of_one_le_right hw.le (one_le_exp_iff.mpr
    (mul_nonneg ht.le (by linarith)))

theorem exceptional (Q : Peak (m*2)) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ n, ∀ {B : Type} [Fintype B], Fintype.card B = 2^n →
      ∀ S : Finset (B × Word m n), S.card ≤ (Q.low n).card →
        ∑ w ∈ S, mass P.p w.2 ≤ (2:ℝ)^n * (2*b^n) := by
  obtain ⟨R,hr,hu⟩ := exists_between (show Q.K/2 < P.K by linarith [P.gap Q])
  have hp := Q.positive
  have hrp : 0 < R := lt_trans (by positivity) hr
  obtain ⟨t,ht,hb⟩ := P.tilt hrp hu
  let a := Q.K/R/2
  let v := ∑ i, P.shifted R t i
  have hv : 0 ≤ v := sum_nonneg fun _ _ => mul_nonneg (P.nonneg _) (exp_pos _).le
  have ha : 0 < a := by unfold a; positivity
  have hlt : a < 1 := by
    unfold a
    rw [div_lt_iff₀ (by norm_num),div_lt_iff₀ hrp]
    linarith
  refine ⟨max a v,ha.trans_le (le_max_left _ _),max_lt hlt hb,?_⟩
  intro n B _ hc S hs
  have h₁ : (S.card:ℝ) * (R^n)⁻¹ ≤ 2^n * a^n := by
    have h₂ := (Nat.cast_le (α := ℝ) |>.mpr hs).trans (Q.count n)
    refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq ?_
    rw [← mul_pow,show 2*a = Q.K * R⁻¹ by unfold a; rw [div_eq_mul_inv Q.K]; ring,
      mul_pow,inv_pow]
  have h₂ : ∑ w ∈ S, mass (P.shifted R t) w.2 ≤ 2^n * v^n := by
    refine (sum_le_univ_sum_of_nonneg (f := fun w : B × Word m n => mass (P.shifted R t) w.2)
      (fun w => prod_nonneg
      (fun _ _ => mul_nonneg (P.nonneg _) (exp_pos _).le))).trans_eq ?_
    rw [Fintype.sum_prod_type]
    simp only [mass_total,sum_const,card_univ,hc,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,v]
  refine (sum_le_sum (s := S) fun w _ => P.mass_estimate hrp ht w.2).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,two_mul,mul_add]
  exact add_le_add
    (h₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (le_max_left _ _) _) (by positivity)))
    (h₂.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv (le_max_right _ _) _) (by positivity)))

end Peak
end
end Shannon.Dyad
