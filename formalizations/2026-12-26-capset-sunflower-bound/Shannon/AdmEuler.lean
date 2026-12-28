module

public import Shannon.AdmRotation
public import Mathlib.Analysis.SpecialFunctions.Choose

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
open Asymptotics Tensor Region Adm Adm.Partition Filter Topology Finset

structure Driver (V : Global adm) where
  u : ℝ
  v : ℝ
  α : ℝ
  β : ℝ
  hu : 0 ≤ u
  hv : 0 ≤ v
  ha : 0 ≤ α
  hb : 0 ≤ β
  k : Tr ℝ
  ka : 0 ≤ k.a
  kb : 0 ≤ k.b
  kc : 0 ≤ k.c
  edge : Through V k
  unit : direction V ![u,v] = 1
  support : ∀ b c, 0 ≤ b → 0 ≤ c → α*b+β*c ≤ direction V ![b,c]

variable {V : Global adm}

def positive (X : Tr ℝ) : Prop := 0 < X.a ∧ 0 < X.b ∧ 0 < X.c
def nonneg (p : Tr ℝ) : Prop := 0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.c
def pairing (p X : Tr ℝ) : ℝ := p.a*X.a+p.b*X.b+p.c*X.c

def Driver.right (d : Driver V) (p : Tr ℝ) : Tr ℝ :=
  ⟨p.b*d.v+p.c*d.k.a*d.u,p.b*d.α*d.u+p.c*d.k.c*d.v,
    p.b*d.β*d.v+p.c*d.k.b*d.u⟩

def Driver.step (d : Driver V) (h : ℝ) (X : Tr ℝ) : Tr ℝ :=
  ⟨X.a,X.b + h*(d.v*X.a+d.α*d.u*X.b+d.β*d.v*X.c),
   X.c + h*(d.k.a*d.u*X.a+d.k.b*d.u*X.c+d.k.c*d.v*X.b)⟩

namespace Driver
variable (d : Driver V) {p X : Tr ℝ} {h : ℝ}

lemma right_nn (hp : nonneg p) : nonneg (d.right p) := by
  obtain ⟨_,hb,hc⟩ := hp
  have hu := d.hu
  have hv := d.hv
  have ha := d.ha
  have hb' := d.hb
  have hk := d.ka
  have hm := d.kb
  have hs := d.kc
  unfold nonneg right
  dsimp
  exact ⟨by positivity,by positivity,by positivity⟩

lemma step_pos (hh : 0 ≤ h) (hx : positive X) : positive (d.step h X) := by
  obtain ⟨h₁,h₂,h₃⟩ := hx
  have hu := d.hu
  have hv := d.hv
  have ha := d.ha
  have hb := d.hb
  have hk := d.ka
  have hm := d.kb
  have hs := d.kc
  unfold positive step
  dsimp
  exact ⟨h₁,by positivity,by positivity⟩

lemma transpose (p X : Tr ℝ) (h : ℝ) :
    pairing p (d.step h X) = pairing p X + h * pairing (d.right p) X := by
  simp only [pairing,step,right]
  ring

/-- The even class of the rotated square supplies the fourth-letter
estimate in the generator. -/
lemma cost_step (hh : 0 ≤ h) (hx : positive X) :
    A V (d.step h X).a (d.step h X).b (d.step h X).c ≤
    A V 1 (h*d.u) (h*d.v) * A V X.a X.b X.c := by
  obtain ⟨ha,hb,hc⟩ := hx
  have hu := d.hu
  have hv := d.hv
  let Y : Tr ℝ := ⟨1,h*d.v,h*d.u⟩
  have hx : Nonneg (vec X) := by intro i; fin_cases i <;> simp [vec,ha.le,hb.le,hc.le]
  have hy : Nonneg (vec Y) := by intro i; fin_cases i <;> simp [vec,Y] <;> positivity
  have hs := d.step_pos hh (X := X) ⟨ha,hb,hc⟩
  have r := (block_ground V hx).rotate (block_ground V hy)
  have price := (ground_cost V Target.signed hx ⟨0,ha⟩).cross
    (ground_cost V Target.signed hy ⟨0,zero_lt_one⟩)
  have H : A V (d.step h X).a (d.step h X).b (d.step h X).c ≤
      A V X.a X.b X.c * A V 1 (h*d.v) (h*d.u) := by
    apply Block.bound (π := nextColour id id) (x := d.step h X) _ price
    refine ⟨r.rel,fun i => Can.le (r.cover i) ?_ ?_⟩
    · fin_cases i <;> simp [vec,hs.1.le,hs.2.1.le,hs.2.2.le]
    fin_cases i
    · simp [vec,step,rotated,Y]
    · change _ ≤ A V (X.b*1+X.a*(h*d.v)) (X.b*(h*d.u)) (X.c*(h*d.v))
      refine le_trans ?_ (Rate.add d.support (by positivity) (by positivity) (by positivity))
      simp [step,vec]
      exact le_of_eq (by ring)
    · change _ ≤ K V (X.c*1) (X.a*(h*d.u)) (X.c*(h*d.u)) (X.b*(h*d.v))
      refine le_trans ?_ (d.edge _ _ _ _ (by positivity) (by positivity)
        (by positivity) (by positivity))
      simp [step,vec]
      exact le_of_eq (by ring)
  rw [mul_comm,A_swap V 1]
  exact H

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

/-- The finite Euler and Taylor sums depend only on the sequence of
payoffs, so the same argument works with and without a joint class. -/
def pascalSum (z : ℕ → ℝ) (h : ℝ) (k n : ℕ) :=
  ∑ j ∈ range (k+1), ((n.choose j : ℝ)*h^j) * z j

def series (z : ℕ → ℝ) (s : ℝ) (k : ℕ) :=
  ∑ j ∈ range (k+1), (s^j / j.factorial) * z j

lemma pascal_begin (z : ℕ → ℝ) (h : ℝ) (k : ℕ) : pascalSum z h k 0 = z 0 := by
  unfold pascalSum
  rw [sum_eq_single_of_mem 0 (by simp) (by
    intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
    simp)]
  simp

lemma pascal_step {z z' : ℕ → ℝ} {k n : ℕ} (hh : 0 ≤ h) (hk : 0 ≤ z (k+1))
    (shift : ∀ j, z' j = z j + h * z (j+1)) :
    pascalSum z h k (n+1) ≤ pascalSum z' h k n := by
  let a (j : ℕ) := (n.choose j : ℝ) * h^j * z j
  let b (j : ℕ) := (n.choose j : ℝ) * h^(j+1) * z (j+1)
  have he : pascalSum z h k (n+1) =
      (∑ j ∈ range (k+1), a j) + ∑ j ∈ range k, b j := by
    unfold pascalSum
    rw [sum_range_succ',sum_range_succ' a,add_right_comm,← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i _
      simp only [Nat.choose_succ_succ, Nat.cast_add,a,b]
      ring
    · simp [a]
  have he' : pascalSum z' h k n =
      (∑ j ∈ range (k+1), a j) + ∑ j ∈ range (k+1), b j := by
    unfold pascalSum
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [shift,a,b,pow_succ]
    ring
  rw [he,he',sum_range_succ b]
  have hn : 0 ≤ b k := mul_nonneg (by positivity) hk
  exact add_le_add le_rfl (le_add_of_nonneg_right hn)

lemma binom_bound (hh : 0 ≤ h) (hp : nonneg p) (hl : Lower V p) (hx : positive X)
    (k n : ℕ) : pascalSum (fun j => pairing (d.right^[j] p) X) h k n ≤
      A V 1 (h*d.u) (h*d.v) ^ n * A V X.a X.b X.c := by
  induction n generalizing X with
  | zero =>
    rw [pascal_begin]
    simpa [pairing] using hl _ _ _ hx.1 hx.2.1 hx.2.2
  | succ n ih =>
    refine le_trans ?_ ((ih (d.step_pos hh hx)).trans ?_)
    · apply pascal_step hh
      · obtain ⟨h₁,h₂,h₃⟩ := d.iter_nn hp (k+1)
        obtain ⟨ha,hb,hc⟩ := hx
        unfold pairing
        positivity
      · intro j
        rw [d.transpose,Function.iterate_succ_apply']
    rw [pow_succ,mul_assoc]
    have hn : 0 ≤ A V 1 (h*d.u) (h*d.v) := Target.signed.nonneg V _
    exact mul_le_mul_of_nonneg_left (d.cost_step hh hx) (pow_nonneg hn _)

def truncation (p X : Tr ℝ) (s : ℝ) (k : ℕ) :=
  ∑ j ∈ range (k+1), (s^j / j.factorial) * pairing (d.right^[j] p) X

variable {z₀ : ℕ → ℝ} {C : ℝ} {k : ℕ}

lemma series_at (hC : 0 < C)
    (h₀ : ∀ {h : ℝ}, 0 ≤ h → ∀ n, pascalSum z₀ h k n ≤ A V 1 (h*d.u) (h*d.v) ^ n * C)
    {s : ℝ} (hs : 0 ≤ s) {z : ℝ} (hz : 0 ≤ z) :
    series z₀ s k ≤ Real.exp (s*(A V z d.u d.v-z)) * C := by
  let t (n : ℕ) := s / n
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*t n) atTop (𝓝 s) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp [t]
    field_simp
  have hlim : Tendsto (fun n => pascalSum z₀ (t n) k n)
      atTop (𝓝 (series z₀ s k)) := by
    unfold series
    refine tendsto_finsetSum _ (fun j _ => Tendsto.mul_const _ ?_)
    have h : (fun n : ℕ => n.choose j * t n ^ j) ~[atTop]
        (fun n => (n * t n) ^ j / j.factorial) :=
      ((isEquivalent_choose j).mul Asymptotics.IsEquivalent.refl).trans
        (Filter.EventuallyEq.isEquivalent (.of_eq (by ext; simp only [Pi.mul_apply]; ring)))
    exact h.tendsto_nhds_iff.mpr ((ht.pow j).div_const _)
  apply le_of_tendsto hlim
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hz0 : Tendsto (fun n => t n * z) atTop (𝓝 0) := by simpa using ht0.mul_const z
  filter_upwards [hz0.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with n hn hn'
  have htn : 0 ≤ t n := div_nonneg hs (Nat.cast_nonneg _)
  apply (h₀ htn n).trans
  apply mul_le_mul_of_nonneg_right _ hC.le
  have e : s*(A V z d.u d.v-z) = (n:ℝ) * (t n * (A V z d.u d.v-z)) := by
    unfold t
    rw [← mul_assoc,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn').ne']
  rw [e,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Target.signed.nonneg V _)
  refine (d.small_step hz htn hn.le).trans ?_
  rw [add_comm]
  exact Real.add_one_le_exp _

lemma series_le (hC : 0 < C)
    (h₀ : ∀ {h : ℝ}, 0 ≤ h → ∀ n, pascalSum z₀ h k n ≤ A V 1 (h*d.u) (h*d.v) ^ n * C)
    {s : ℝ} (hs : 0 ≤ s) : series z₀ s k ≤ Real.exp s * C := by
  rcases hs.eq_or_lt with e|hs'
  · simpa [← e] using d.series_at hC h₀ hs (z := 0) le_rfl
  by_cases hW : 0 < series z₀ s k
  · have h : Real.log (series z₀ s k / C) / s ≤
        direction V ![d.u,d.v] := by
      apply le_dir
      intro z hz
      rw [div_le_iff₀' hs',Real.log_le_iff_le_exp (div_pos hW hC),div_le_iff₀ hC]
      exact d.series_at hC h₀ hs hz
    rw [d.unit,div_le_iff₀ hs',one_mul,Real.log_le_iff_le_exp (div_pos hW hC),
      div_le_iff₀ hC] at h
    exact h
  exact (le_of_not_gt hW).trans (by positivity)

lemma truncation_le (hp : nonneg p) (hl : Lower V p) (hx : positive X)
    {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    d.truncation p X s k ≤ Real.exp s * A V X.a X.b X.c :=
  d.series_le (hx.1.trans_le (Target.signed.lower V ![X.a,X.b,X.c] 0))
    (z₀ := fun j => pairing (d.right^[j] p) X) (k := k)
    (fun hh => d.binom_bound hh hp hl hx k) hs

end Driver
end Shannon.AdmEvolution
