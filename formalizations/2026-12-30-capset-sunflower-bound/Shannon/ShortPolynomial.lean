module

public import Shannon.PointContact

@[expose] public section

/-!
# A polynomial lower bound for the finite point recurrence

Use the same supporting line throughout. Write the point price as
q plus a gain scaled by 25/(64q). At zero and one outside axes we
can take normalized gains 3/5 and 1/5. At every larger size, iteration of an
affine binomial average gives a polynomial with nonnegative increments.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

namespace bin
variable {f g : ℕ → ℝ}

lemma mono (n : ℕ) (h : ∀ i ≤ n, f i ≤ g i) : bin n f ≤ bin n g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [bin,bin]
    exact div_le_div_of_nonneg_right (add_le_add (ih (fun i hi => h i (by omega)))
      (ih (f := fun i => f (i+1)) (g := fun i => g (i+1)) fun i hi => h (i+1) (by omega)))
      (by norm_num)

@[simp] lemma const (n : ℕ) (c : ℝ) : bin n (fun _ => c) = c := by
  induction n <;> simp [bin, *]

lemma add (n : ℕ) (f g : ℕ → ℝ) : bin n (fun i => f i + g i) = bin n f + bin n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [bin,bin,bin,ih f g,ih (fun i => f (i+1)) (fun i => g (i+1))]
    ring

lemma mul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) : bin n (fun i => c*f i) = c*bin n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [bin,bin,ih f,ih (fun i => f (i+1))]
    ring

lemma less_eq (n : ℕ) (f : ℕ → ℝ) : bin n (Chart.less f n) = bin n f - f n/2^n := by
  have eq : bin n f = bin n (fun i => Chart.less f n i + f n * ind (i=n)) := by
    refine congr fun i hi => ?_
    rcases hi.eq_or_lt with rfl|h <;> simp [Chart.less,ind, *,ne_of_lt]
  rw [add,mul,top] at eq
  rw [mul_one_div] at eq
  linarith

lemma lower (n : ℕ) (h : ∀ i, 0 ≤ f i) : (f 0 + n*f 1)/2^n ≤ bin n f := by
  have first (n : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) : g 0/2^n ≤ bin n g := by
    induction n with
    | zero => simp [bin]
    | succ n ih =>
      have u := mono n (f := fun _ => 0) (g := fun i => g (i+1)) fun _ _ => hg _
      rw [const] at u
      rw [bin,pow_succ,div_mul_eq_div_div]
      linarith only [ih,u]
  induction n with
  | zero => simp [bin]
  | succ n ih =>
    have e := first n (fun i => f (i+1)) fun _ => h _
    change f 1/2^n ≤ _ at e
    rw [bin,pow_succ,div_mul_eq_div_div,Nat.cast_succ]
    refine le_trans ?_ (div_le_div_of_nonneg_right (add_le_add ih e) (by norm_num))
    exact le_of_eq (by ring)

end bin

namespace Short
variable {V : Global cap} {b q : ℝ}

def seed : ℕ → ℝ
  | 0 => 3/5
  | 1 => 1/5
  | n+2 => (8/25)/2^(n+2)

def debit : ℕ → ℝ
  | 0 => 3/10
  | n+1 => seed (n+1)

def gain (b : ℝ) : ℕ → ℕ → ℝ
  | 0 => seed
  | d+1 => fun n => seed n + b * (bin n (gain b d)/2 - debit n)

lemma seed_pos (n : ℕ) : 0 < seed n := by
  match n with
  | 0 | 1 | _+2 => rw [seed]; positivity

lemma initial (n : ℕ) : debit n ≤ bin n seed/2 := by
  match n with
  | 0 | 1 => norm_num [debit,seed,bin]
  | n+2 =>
    rw [debit,seed,show (8/25:ℝ)/2^(n+2) = ((16/25)/2^(n+2))/2 by ring]
    refine div_le_div_of_nonneg_right (le_trans ?_ (bin.lower _ fun _ => (seed_pos _).le))
      (by norm_num)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    norm_num [seed]; linarith [(Nat.cast_nonneg (α := ℝ) n)]

lemma increasing (hb : 0 ≤ b) (d n : ℕ) : gain b d n ≤ gain b (d+1) n := by
  induction d generalizing n with
  | zero =>
    rw [gain,gain,gain]
    exact le_add_of_nonneg_right (mul_nonneg hb (sub_nonneg.mpr (initial n)))
  | succ d ih =>
    rw [gain,gain]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub
      (div_le_div_of_nonneg_right (bin.mono n (fun i _ => ih i)) (by norm_num)) le_rfl) hb)

lemma gain_bounds (hb : 0 ≤ b) (hb' : b ≤ 1) (d n : ℕ) :
    seed n ≤ gain b d n ∧ gain b d n ≤ 3/5 := by
  induction d generalizing n with
  | zero =>
    rw [gain]
    refine ⟨le_rfl,?_⟩
    match n with
    | 0 | 1 => norm_num [seed]
    | n+2 =>
      rw [seed]
      exact le_trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))) (by norm_num)
  | succ d ih =>
    refine ⟨(ih n).1.trans (increasing hb d n),?_⟩
    have e := bin.mono n (f := gain b d) (g := fun _ => 3/5) fun i _ => (ih i).2
    rw [bin.const] at e
    have a : seed n - debit n ≤ 3/10 := by
      cases n <;> norm_num [seed,debit]
    have u := (bin.mono n (f := seed) (g := gain b d) fun i _ => (ih i).1)
    have l : 0 ≤ bin n (gain b d)/2 - debit n := by linarith only [u,initial n]
    rw [gain]
    linarith only [e,a,mul_le_of_le_one_left l hb']

lemma small (b : ℝ) (d : ℕ) : gain b d 0 = 3/5 ∧ gain b d 1 = 1/5 := by
  induction d with
  | zero => norm_num [gain,seed]
  | succ d ih =>
    rw [gain]
    norm_num [bin,ih.1,ih.2,seed,debit]

/-- The scale agrees with the old point budget at 5/8 and
uses part of the remaining budget at the lower contacts. -/
def budget (q : ℝ) := 25/64 * q⁻¹

lemma budget_bounds (h : PointLine V q b) :
    q ≤ budget q ∧ 16/25*budget q ≤ q ∧ q+3/5*budget q ≤ 1 := by
  have hp : 0 < q := by linarith [h.half]
  have e : q * budget q = 25/64 := by unfold budget; field_simp
  refine ⟨le_of_mul_le_mul_left ?_ hp,le_of_mul_le_mul_left ?_ hp,le_of_mul_le_mul_left ?_ hp⟩
  · nlinarith only [e,mul_nonneg (sub_nonneg.mpr h.hi) (show 0 ≤ 5/8+q by positivity)]
  · nlinarith only [e,mul_nonneg (sub_nonneg.mpr h.half) (show 0 ≤ q+1/2 by positivity)]
  · linarith only [e,mul_nonneg (sub_nonneg.mpr h.hi) (sub_nonneg.mpr h.half),h.hi]

def point (q b : ℝ) (d n : ℕ) := q + budget q*gain b d n
def entry (q b : ℝ) (d n : ℕ) := bin n (point q b d)

lemma entry_bounds (h : PointLine V q b) (d n : ℕ) :
    q ≤ entry q b d n ∧ entry q b d n ≤ 1 := by
  have hq : 0 ≤ q := by linarith [h.lo]
  have e (i : ℕ) : q ≤ point q b d i ∧ point q b d i ≤ 1 := by
    obtain ⟨a,c⟩ := gain_bounds h.pos.le h.le d i
    unfold point
    have hB := hq.trans (budget_bounds h).1
    have t := mul_le_mul_of_nonneg_left c hB
    constructor <;> linarith only [(budget_bounds h).2.2,t,mul_nonneg hB ((seed_pos i).le.trans a)]
  unfold entry
  exact ⟨(bin.const n q).symm.le.trans (bin.mono _ fun i _ => (e i).1),
    (bin.mono n (g := fun _ => 1) fun i _ => (e i).2).trans (bin.const _ _).le⟩

private lemma step (h : PointLine V q b) (d n : ℕ) :
    den n * point q b d n ≤ S V 1 (bin n (Chart.less (point q b d) n))/2 := by
  have hq : 0 < q := by linarith [h.lo]
  have hg := small b d
  obtain ⟨hB,hd,hC⟩ := budget_bounds h
  have hD := hq.le.trans hB
  rcases n with _|_|n
  · have r : 1 ≤ S V 1 0 := ordered.lower V ![1,0] 0
    norm_num [Chart.less,bin,den,point,hg.1]
    linarith only [hC,r]
  · have eq : bin 1 (Chart.less (point q b d) 1) = (q+3/5*budget q)/2 := by
      norm_num [bin,Chart.less,point,hg.1]; ring
    rw [eq,point,hg.2]
    norm_num [den]
    have r := h.short ( (q+3/5*budget q)/2 ) (by positivity) (by linarith only [hd,hD])
    linarith only [r]
  let N := n+2
  let f := gain b d
  let x : ℝ := 1/2^N
  have hx : 0 < x := by unfold x; positivity
  have nd : den N = 1-x/2 := by rw [den,pow_succ,div_mul_eq_div_div]
  have hf (i : ℕ) : 0 ≤ f i := (seed_pos i).le.trans (gain_bounds h.pos.le h.le d i).1
  have e : x*(1+f N) ≤ bin N f := by
    have u := bin.lower N (f := Chart.less f N) (fun i => by
      unfold Chart.less; split; exact hf _; exact le_rfl)
    have e₁ : Chart.less f N 0 = 3/5 := by simp [Chart.less,N,f,hg.1]
    have e₂ : Chart.less f N 1 = 1/5 := by simp [Chart.less,N,f,hg.2]
    rw [e₁,e₂,bin.less_eq] at u
    have v : 1/2^N ≤ ((3:ℝ)/5 + N*(1/5))/2^N := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold N; push_cast; linarith [(Nat.cast_nonneg (α := ℝ) n)]
    unfold x
    rw [mul_add,mul_one,mul_comm _ (f N),mul_one_div]
    linarith only [u,v]
  have eq : bin N (Chart.less (point q b d) N) =
      q + (budget q * bin N f - x*(q+budget q*f N)) := by
    rw [bin.less_eq]
    unfold point x f
    rw [bin.add _ (fun _ => q),bin.mul,bin.const]
    ring
  rw [eq]
  have t : 0 ≤ budget q * bin N f - x*(q+budget q*f N) := by
    linarith only [mul_le_mul_of_nonneg_left e hD,mul_le_mul_of_nonneg_left hB hx.le]
  have l := h.line _ (by linarith only [hq,t]) (le_add_of_nonneg_right t)
  have r : f N ≤ 8/25*x + b*(bin N f/2 - 8/25*x) := by
    have u := increasing h.pos.le d N
    simp only [gain] at u
    rw [show debit N = seed N by rfl,show seed N = 8/25*x by
      unfold x N; rw [seed]; ring] at u
    exact u
  change den N * (q+budget q*f N) ≤ _
  rw [nd]
  linarith only [l,mul_le_mul_of_nonneg_left r hD,
    mul_nonneg (mul_nonneg hx.le (sub_nonneg.mpr h.le)) (sub_nonneg.mpr hd),
    mul_nonneg (mul_nonneg (mul_nonneg hD hx.le) (hf N)) (sub_nonneg.mpr h.le)]

theorem valid (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (h : PointLine V q b) (d n : ℕ) : Entry E (some n) V (entry q b d n) :=
  shortened E (fun i _ => step h d i)

end Short
end Shannon.Layer.Active
