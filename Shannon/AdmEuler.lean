module

public import Shannon.AdmDirections

@[expose] public section

/-!
# A finite Taylor lower form from the signed square

A unit direction is represented by the infimum of A(a,u,v)-a. For
each fixed a, small Euler steps cost at most 1+h(A(a,u,v)-a).
For n steps of size s/n the degree-j coefficient of the resulting
lower form is binomial(n,j) (s/n)^j. Keeping just a fixed prefix and
passing to the limit avoids any regularity assumption on the price.
-/
noncomputable section
namespace Shannon.AdmEvolution
open Tensor Adm Filter Topology Finset

structure Driver (V : Global adm) where
  u : ℝ
  v : ℝ
  α : ℝ
  β : ℝ
  hu : 0 ≤ u
  hv : 0 ≤ v
  ha : 0 ≤ α
  hb : 0 ≤ β
  unit : direction V ![u,v] = 1
  support : ∀ b c, 0 ≤ b → 0 ≤ c → α*b+β*c ≤ direction V ![b,c]

variable {V : Global adm}

def positive (X : Tr ℝ) : Prop := 0 < X.a ∧ 0 < X.b ∧ 0 < X.c
def nonneg (p : Tr ℝ) : Prop := 0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.c
def pairing (p X : Tr ℝ) : ℝ := p.a*X.a+p.b*X.b+p.c*X.c

def Driver.right (d : Driver V) (p : Tr ℝ) : Tr ℝ :=
  ⟨p.b*d.v+p.c*d.u,p.b*d.α*d.u+p.c*lam V*d.v,p.b*d.β*d.v⟩

def Driver.step (d : Driver V) (h : ℝ) (X : Tr ℝ) : Tr ℝ :=
  ⟨X.a,X.b + h*(d.v*X.a+d.α*d.u*X.b+d.β*d.v*X.c),
   X.c + h*(d.u*X.a+lam V*d.v*X.b)⟩

namespace Driver
variable (d : Driver V) {p X : Tr ℝ} {h : ℝ}

lemma right_nn (hp : nonneg p) : nonneg (d.right p) := by
  obtain ⟨_,hb,hc⟩ := hp
  have hu := d.hu
  have hv := d.hv
  have ha := d.ha
  have hb' := d.hb
  have hl := lam_pos V
  unfold nonneg right
  dsimp
  exact ⟨by positivity,by positivity,by positivity⟩

lemma step_pos (hh : 0 ≤ h) (hx : positive X) : positive (d.step h X) := by
  obtain ⟨h₁,h₂,h₃⟩ := hx
  have hu := d.hu
  have hv := d.hv
  have ha := d.ha
  have hb := d.hb
  have hl := lam_pos V
  unfold positive step
  dsimp
  exact ⟨h₁,by positivity,by positivity⟩

lemma transpose (p X : Tr ℝ) (h : ℝ) :
    pairing p (d.step h X) = pairing p X + h * pairing (d.right p) X := by
  simp only [pairing,step,right]
  ring

/-- A nonnegative direction may lie on the boundary. Use a positive
perturbation in the square and send its cost to zero. -/
lemma cost_step (hh : 0 ≤ h) (hx : positive X) :
    A V (d.step h X).a (d.step h X).b (d.step h X).c ≤
    A V 1 (h*d.u) (h*d.v) * A V X.a X.b X.c := by
  obtain ⟨ha,hb,hc⟩ := hx
  have hu := d.hu
  have hv := d.hv
  have hα := d.ha
  have hβ := d.hb
  have hl := lam_pos V
  have hX : 0 < A V X.a X.b X.c :=
    ha.trans_le (Target.signed.lower V ![X.a,X.b,X.c] 0)
  apply le_of_forall_pos_le_add
  intro ε he
  let t := ε / (2 * A V X.a X.b X.c)
  have ht : 0 < t := by unfold t; positivity
  let r := h*d.u+t
  let s := h*d.v+t
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  have hq := square V r s _ _ _ hr hs ha hb hc
  have hA := (d.support (r*X.b) (s*X.c) (by positivity) (by positivity)).trans
    (dir_le V _ (a := X.b+s*X.a) (by positivity))
  change _ ≤ A V (X.b+s*X.a) (r*X.b) (s*X.c) - (X.b+s*X.a) at hA
  have hS := (endpointLaws V).sun_estimate (s*X.b) (X.c+r*X.a)
    (by positivity) (by positivity)
  change X.c+r*X.a+lam V*(s*X.b) ≤ _ at hS
  have hlb : (d.step h X).b ≤ A V (X.b+s*X.a) (r*X.b) (s*X.c) := by
    dsimp only [step]
    unfold r s at hA ⊢
    linarith only [hA,mul_pos ht ha,mul_nonneg (mul_nonneg hα ht.le) hb.le,
      mul_nonneg (mul_nonneg hβ ht.le) hc.le]
  have hlc : (d.step h X).c ≤ S V (s*X.b) (X.c+r*X.a) := by
    dsimp only [step]
    unfold r s at hS ⊢
    linarith only [hS,mul_pos ht ha,mul_pos (mul_pos hl ht) hb]
  have hpos := d.step_pos hh (X := X) ⟨ha,hb,hc⟩
  refine ((A_mono V _ _ _ _ _ hpos.1.le hpos.2.1.le hpos.2.2.le hlb hlc).trans hq).trans ?_
  have ht' : A V 1 r s ≤ A V 1 (h*d.u) (h*d.v) + 2*t := by
    have h0 : ∀ i, 0 ≤ ![1,h*d.u,h*d.v] i := by intro i; fin_cases i <;> simp <;> positivity
    have h1 : ∀ i, 0 ≤ ![0,t,t] i := by intro i; fin_cases i <;> simp [ht.le]
    apply (Target.signed.combine V h0 h1 ?_).trans (add_le_add le_rfl
      ((Target.signed.upper V h1).trans (by simp [Fin.sum_univ_succ,two_mul])))
    intro i
    fin_cases i <;> simp [r,s]
  have hten : 2*t*A V X.a X.b X.c = ε := by unfold t; field_simp
  exact (mul_le_mul_of_nonneg_right ht' hX.le).trans_eq (by rw [add_mul,hten])


lemma small_step {z : ℝ} (hz : 0 ≤ z) (hh : 0 ≤ h) (hs : h*z ≤ 1) :
    A V 1 (h*d.u) (h*d.v) ≤ 1 + h*(A V z d.u d.v-z) := by
  have h0 : ∀ i, 0 ≤ ![z,d.u,d.v] i := by
    intro i
    fin_cases i <;> simp [hz,d.hu,d.hv]
  have h1 : ∀ i, (0:ℝ) ≤ ![1,0,0] i := by intro i; fin_cases i <;> norm_num
  have h2 := Target.signed.mix V (w := ![1,h*d.u,h*d.v]) h0 h1 hh
    (sub_nonneg.mpr hs) (by intro i; fin_cases i <;> simp)
  have h3 : Target.signed.price V ![1,0,0] ≤ 1 :=
    (Target.signed.upper V h1).trans (by simp [Fin.sum_univ_succ])
  refine h2.trans ?_
  unfold A
  linarith only [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hs)]

lemma iter_nn (hp : nonneg p) (n : ℕ) : nonneg (d.right^[n] p) := by
  induction n with
  | zero => exact hp
  | succ n ih => rw [Function.iterate_succ_apply']; exact d.right_nn ih

def binom (p X : Tr ℝ) (h : ℝ) (k n : ℕ) :=
  ∑ j ∈ range (k+1), ((n.choose j : ℝ)*h^j) * pairing (d.right^[j] p) X

lemma pascal (hh : 0 ≤ h) (hp : nonneg p) (hx : positive X) (k n : ℕ) :
    d.binom p X h k (n+1) ≤ d.binom p (d.step h X) h k n := by
  let z (j : ℕ) := pairing (d.right^[j] p) X
  let a (j : ℕ) := (n.choose j : ℝ) * h^j * z j
  let b (j : ℕ) := (n.choose j : ℝ) * h^(j+1) * z (j+1)
  have he : d.binom p X h k (n+1) =
      (∑ j ∈ range (k+1), a j) + ∑ j ∈ range k, b j := by
    unfold binom
    rw [sum_range_succ',sum_range_succ' a,add_right_comm,← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i _
      simp only [Nat.choose_succ_succ, Nat.cast_add,a,b,z]
      ring
    · simp [a,z]
  have he' : d.binom p (d.step h X) h k n =
      (∑ j ∈ range (k+1), a j) + ∑ j ∈ range (k+1), b j := by
    unfold binom
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [d.transpose,a,b,z,Function.iterate_succ_apply',pow_succ]
    ring
  rw [he,he',sum_range_succ b]
  have hn : 0 ≤ b k := by
    obtain ⟨h₁,h₂,h₃⟩ := d.iter_nn hp (k+1)
    obtain ⟨ha,hb,hc⟩ := hx
    dsimp only [b,z,pairing]
    positivity
  exact add_le_add le_rfl (le_add_of_nonneg_right hn)

lemma binom_bound (hh : 0 ≤ h) (hp : nonneg p) (hl : Lower V p) (hx : positive X)
    (k n : ℕ) : d.binom p X h k n ≤ A V 1 (h*d.u) (h*d.v) ^ n * A V X.a X.b X.c := by
  induction n generalizing X with
  | zero =>
    unfold binom
    rw [sum_eq_single_of_mem 0 (by simp) (by
      intro j _ hj
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
      simp)]
    simpa [pairing] using hl _ _ _ hx.1 hx.2.1 hx.2.2
  | succ n ih =>
    refine (d.pascal hh hp hx k n).trans ((ih (d.step_pos hh hx)).trans ?_)
    rw [pow_succ,mul_assoc]
    have hn : 0 ≤ A V 1 (h*d.u) (h*d.v) := Target.signed.nonneg V _
    exact mul_le_mul_of_nonneg_left (d.cost_step hh hx) (pow_nonneg hn _)

def truncation (p X : Tr ℝ) (s : ℝ) (k : ℕ) :=
  ∑ j ∈ range (k+1), (s^j / j.factorial) * pairing (d.right^[j] p) X

lemma truncation_at (hp : nonneg p) (hl : Lower V p) (hx : positive X)
    {s : ℝ} (hs : 0 ≤ s) (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    d.truncation p X s k ≤ Real.exp (s*(A V z d.u d.v-z)) * A V X.a X.b X.c := by
  let t (n : ℕ) := s / n
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*t n) atTop (𝓝 s) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp [t]
    field_simp
  have hlim : Tendsto (fun n => d.binom p X (t n) k n)
      atTop (𝓝 (d.truncation p X s k)) := by
    unfold truncation
    exact tendsto_finsetSum _ (fun j _ =>
      (ProbabilityTheory.tendsto_choose_mul_pow_atTop (p := t) j ht).mul_const _)
  apply le_of_tendsto hlim
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hz0 : Tendsto (fun n => t n * z) atTop (𝓝 0) := by simpa using ht0.mul_const z
  filter_upwards [hz0.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with n hn hn'
  have htn : 0 ≤ t n := div_nonneg hs (Nat.cast_nonneg _)
  apply (d.binom_bound htn hp hl hx k n).trans
  apply mul_le_mul_of_nonneg_right _ (Target.signed.nonneg V _)
  have e : s*(A V z d.u d.v-z) = (n:ℝ) * (t n * (A V z d.u d.v-z)) := by
    unfold t
    rw [← mul_assoc,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn').ne']
  rw [e,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Target.signed.nonneg V _)
  refine (d.small_step hz htn hn.le).trans ?_
  rw [add_comm]
  exact Real.add_one_le_exp _


lemma truncation_le (hp : nonneg p) (hl : Lower V p) (hx : positive X)
    {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    d.truncation p X s k ≤ Real.exp s * A V X.a X.b X.c := by
  rcases hs.eq_or_lt with e|hs'
  · simpa [← e] using d.truncation_at hp hl hx hs k (z := 0) le_rfl
  have hP : 0 < A V X.a X.b X.c :=
    hx.1.trans_le (Target.signed.lower V ![X.a,X.b,X.c] 0)
  by_cases hW : 0 < d.truncation p X s k
  · have h : Real.log (d.truncation p X s k / A V X.a X.b X.c) / s ≤
        direction V ![d.u,d.v] := by
      apply le_dir
      intro z hz
      rw [div_le_iff₀' hs',Real.log_le_iff_le_exp (div_pos hW hP),div_le_iff₀ hP]
      exact d.truncation_at hp hl hx hs k hz
    rw [d.unit,div_le_iff₀ hs',one_mul,Real.log_le_iff_le_exp (div_pos hW hP),
      div_le_iff₀ hP] at h
    exact h
  exact (le_of_not_gt hW).trans (by positivity)

end Driver
end Shannon.AdmEvolution
