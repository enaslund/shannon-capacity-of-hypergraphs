module

public import Shannon.AdmEvolution

@[expose] public section

/-!
# Integrated binary steps

For time t, put h = (t + ε)/n and append n signed factors of weights
(1,0,h/λ). We discount by exp(−t−2ε). This small slack lets us choose
one finite n that works for the entire calculation at time t, using
the first ten coefficients of the exponential series.

At higher levels the weight is a sum over possible lengths of the
appended string. Recursive summation keeps the same string available
for every use of a class, including both members of a disjoint pair.
-/

noncomputable section
namespace Shannon.Adm.Partition.Pulse
open Asymptotics Tensor AdmEvolution Filter Topology Finset

def time (t : ℕ) := (t:ℝ) / grid
def factor (t : ℕ) := Real.exp (-time (t+2))
def weight (t j : ℕ) := factor t * (time t ^ j / j.factorial)

lemma time_nn (t : ℕ) : 0 ≤ time t := by unfold time; positivity

lemma time_lt {s t : ℕ} (h : s < t) : time s < time t :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (Nat.cast_pos.mpr gp)

lemma weight_nn (t j : ℕ) : 0 ≤ weight t j := by
  unfold weight factor
  have ht := time_nn t
  positivity

structure Span where
  n : ℕ
  h : ℝ
  nn : 0 ≤ h

def Valid (V : Global adm) (t : ℕ) (r : Span) :=
  factor t * A V 1 0 (r.h*(lam V)⁻¹)^r.n ≤ 1 ∧
  ∀ j < 10, time t ^ j / j.factorial ≤ (r.n.choose j:ℝ)*r.h^j

private def binary (V : Global adm) : Driver V := by
  have hp := lam_pos V
  refine ⟨(lam V)⁻¹,0,lam V,0,by positivity,le_rfl,hp.le,le_rfl,
    ⟨1,0,lam V⟩,zero_le_one,le_rfl,hp.le,through_zero V,?_,?_⟩
  · have e := dir_scale V zero_le_one (le_refl 0) (inv_nonneg.mpr hp.le)
    rw [mul_one,mul_zero,dir_axis,inv_mul_cancel₀ hp.ne'] at e
    exact e
  · intro r s hr hs
    simpa using dir_left V hr hs

private lemma eventually_cost (V : Global adm) (t : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      factor t * A V 1 0 ((time (t+1)/n)*(lam V)⁻¹)^n ≤ 1 := by
  let d := binary V
  let u := time (t+1)
  let v := time (t+2)
  have h₁ : 0 < u := (time_nn t).trans_lt (time_lt (by omega))
  have h₂ : u < v := time_lt (by omega)
  obtain ⟨a,ha,h⟩ : ∃ a : ℝ, 0 ≤ a ∧ A V a d.u d.v - a < v/u := by
    by_contra! he
    have h := le_dir V (r := v/u) ![d.u,d.v] he
    rw [d.unit,div_le_iff₀ h₁,one_mul] at h
    exact h₂.not_ge h
  let g (n : ℕ) := u / n
  have hg : Tendsto g atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hga : Tendsto (fun n => g n*a) atTop (𝓝 0) := by simpa using hg.mul_const a
  filter_upwards [hga.eventually (gt_mem_nhds zero_lt_one),eventually_gt_atTop 0] with n hn hn'
  have hp : 0 ≤ g n := div_nonneg h₁.le (Nat.cast_nonneg _)
  have hs := d.small_step ha hp hn.le
  have q : A V 1 (g n*d.u) (g n*d.v)^n ≤ Real.exp v := by
    have k := hs.trans (show 1 + _ ≤ Real.exp (g n*(A V a d.u d.v-a)) by
      rw [add_comm]
      exact Real.add_one_le_exp _)
    refine (pow_le_pow_left₀ (Target.signed.nonneg V _) k n).trans ?_
    rw [← Real.exp_nat_mul,← mul_assoc]
    have he : (n:ℝ)*g n = u := mul_div_cancel₀ u (Nat.cast_pos.mpr hn').ne'
    rw [he]
    exact (Real.exp_le_exp).mpr (le_of_lt ((lt_div_iff₀' h₁).mp h))
  rw [A_swap V 1,show (0:ℝ) = g n*d.v from (mul_zero _).symm]
  refine (mul_le_mul_of_nonneg_left q (Real.exp_pos (-v)).le).trans ?_
  exact le_of_eq (by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])

private lemma eventually_weight (t j : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      time t ^ j / j.factorial ≤ (n.choose j:ℝ)*(time (t+1)/n)^j := by
  by_cases hj : j = 0
  · simp [hj]
  let u := time (t+1)
  let g (n : ℕ) := u / n
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*g n) atTop (𝓝 u) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp [g]
    field_simp
  have h : (fun n : ℕ => n.choose j * g n ^ j) ~[atTop]
      (fun n => (n * g n) ^ j / j.factorial) :=
    ((isEquivalent_choose j).mul Asymptotics.IsEquivalent.refl).trans
      (Filter.EventuallyEq.isEquivalent (.of_eq (by ext; simp only [Pi.mul_apply]; ring)))
  have he := h.tendsto_nhds_iff.mpr ((ht.pow j).div_const _)
  have e : time t ^ j / j.factorial < u ^ j / j.factorial :=
    div_lt_div_of_pos_right (pow_lt_pow_left₀ (time_lt (by omega)) (time_nn t) hj)
      (by positivity)
  filter_upwards [he.eventually (lt_mem_nhds e)] with n hn
  exact hn.le

theorem exists_span (V : Global adm) (t : ℕ) : ∃ r : Span, Valid V t r := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ j : Fin 10,
      time t ^ j.val / j.val.factorial ≤ (n.choose j.val:ℝ)*(time (t+1)/n)^j.val :=
    eventually_all.mpr fun j => eventually_weight t j
  obtain ⟨n,hn,hw⟩ := ((eventually_cost V t).and h).exists
  exact ⟨⟨n,time (t+1)/n,div_nonneg (time_nn _) (Nat.cast_nonneg _)⟩,hn,
    fun j hj => hw ⟨j,hj⟩⟩

namespace Span
variable (r : Span) (t : ℕ)

def upto (f : ℕ → ℝ) (n : ℕ) := r.h * ∑ i ∈ range n, f i

def avg : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => factor t * f r.n
  | j+1, f => avg j (r.upto f)

lemma avg_add (j : ℕ) (f g : ℕ → ℝ) :
    r.avg t j (fun n => f n + g n) = r.avg t j f + r.avg t j g := by
  induction j generalizing f g with
  | zero => simp [avg,mul_add]
  | succ j ih =>
    simp only [avg]
    rw [← ih]
    congr 1
    ext n
    simp [upto,sum_add_distrib,mul_add]

lemma avg_mul (j : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    r.avg t j (fun n => a*f n) = a*r.avg t j f := by
  induction j generalizing f with
  | zero => simp [avg,mul_left_comm]
  | succ j ih =>
    simp only [avg]
    rw [← ih]
    congr 1
    ext n
    simp [upto,← Finset.mul_sum,mul_left_comm]

lemma avg_zero (j) : r.avg t j (fun _ => 0) = 0 := by
  simpa using r.avg_mul t j 0 (fun _ => 0)

lemma avg_nn (j) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ r.avg t j f := by
  induction j generalizing f with
  | zero => exact mul_nonneg (Real.exp_pos _).le (hf _)
  | succ j ih =>
    rw [avg]
    exact ih fun n => mul_nonneg r.nn (sum_nonneg fun _ _ => hf _)

private lemma choose_sum (n k : ℕ) :
    ∑ i ∈ range n, (i.choose k:ℝ) = n.choose (k+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ,Nat.cast_add,add_comm]

private lemma avg_choose (j k : ℕ) (a : ℝ) :
    r.avg t j (fun i => (i.choose k:ℝ)*r.h^k*a) =
      factor t * ((r.n.choose (k+j):ℝ)*r.h^(k+j))*a := by
  induction j generalizing k with
  | zero => simp [avg,mul_assoc]
  | succ j ih =>
    have h : r.upto (fun i => (i.choose k:ℝ)*r.h^k*a) =
        fun i => (i.choose (k+1):ℝ)*r.h^(k+1)*a := by
      ext i
      simp only [upto,← Finset.sum_mul,choose_sum,pow_succ]
      ring
    rw [avg,h,ih,show k+1+j = k+(j+1) by omega]

lemma avg_const (j : ℕ) (a : ℝ) :
    r.avg t j (fun _ => a) = factor t * ((r.n.choose j:ℝ)*r.h^j)*a := by
  simpa using r.avg_choose t j 0 a

lemma lower {V : Global adm} (e : Valid V t r) {j : ℕ} (hj : j < 10)
    {a : ℝ} (ha : 0 ≤ a) :
    weight t j * a ≤ r.avg t j (fun _ => a) := by
  rw [avg_const]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (e.2 j hj) (Real.exp_pos _).le) ha

end Span
end Shannon.Adm.Partition.Pulse
end
