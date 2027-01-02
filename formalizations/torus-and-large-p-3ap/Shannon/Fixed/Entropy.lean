module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Entropy of one digit in a triple

Choose a triple of digits with sum m−1, then a uniform position in the
triple. Maximize the entropy of the resulting digit over all laws on
the triples. We will use the same optimization for two purposes.
Its joint law supplies random tests and its marginal bounds the
number of monomials needed to pass those tests.
-/

namespace Shannon.Dyad
open Finset Real
noncomputable section

structure Triple (m : ℕ) where
  a : Fin m
  b : Fin m
  c : Fin m
  total : a.val + b.val + c.val = m-1
  deriving DecidableEq

variable {m : ℕ}

instance : Fintype (Triple m) := Fintype.ofEquiv
  {t : Fin m × Fin m × Fin m // t.1.val+t.2.1.val+t.2.2.val = m-1}
  ⟨fun t => ⟨t.val.1,t.val.2.1,t.val.2.2,t.property⟩,
   fun t => ⟨(t.a,t.b,t.c),t.total⟩,fun _ => rfl,fun _ => rfl⟩

def Triple.first (i : Fin m) : Triple m :=
  ⟨i,⟨0,by have := i.isLt; omega⟩,⟨m-1-i.val,by omega⟩,by simp; omega⟩

def Triple.avg (e : Triple m) (f : Fin m → ℝ) := (f e.a + f e.b + f e.c) / 3

def marginal (μ : Triple m → ℝ) (i : Fin m) :=
  ∑ e, μ e * e.avg (Pi.single i 1)

lemma average (μ : Triple m → ℝ) (f : Fin m → ℝ) :
    ∑ i, marginal μ i * f i = ∑ e, μ e * e.avg f := by
  simp only [marginal,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [mul_assoc,← mul_sum,Triple.avg,div_eq_mul_inv,add_mul,
    sum_add_distrib,Pi.single_apply,ite_mul,one_mul,zero_mul]
  simp
  left; ring

lemma point (e : Triple m) (f : Fin m → ℝ) :
    ∑ i, marginal (Pi.single e 1) i * f i = e.avg f := by
  simp [average,Pi.single_apply,ite_mul]

lemma marginal_mix (μ ν : Triple m → ℝ) (x y : ℝ) (i : Fin m) :
    marginal (x • μ + y • ν) i = x * marginal μ i + y * marginal ν i := by
  simp only [marginal,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    sum_add_distrib,mul_sum]

def simplex (ι : Type) [Fintype ι] : Set (ι → ℝ) :=
  {v | (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1}

lemma simplex_compact (ι : Type) [Fintype ι] : IsCompact (simplex ι) := by
  have he : simplex ι = Set.Ici 0 ∩ {v : ι → ℝ | ∑ i, v i = 1} := rfl
  apply (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset
  · rw [he]
    exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
  exact fun v hv => ⟨hv.1, fun i =>
    (single_le_sum (fun j _ => hv.1 j) (mem_univ i)).trans_eq hv.2⟩

lemma simplex_point {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    Pi.single i (1:ℝ) ∈ simplex ι :=
  ⟨fun j => by simp [Pi.single_apply]; split <;> norm_num,by simp [Pi.single_apply]⟩

lemma marginal_mem {μ : Triple m → ℝ} (h : μ ∈ simplex (Triple m)) :
    marginal μ ∈ simplex (Fin m) := by
  constructor
  · intro i
    unfold marginal
    refine sum_nonneg fun e _ => mul_nonneg (h.1 e) ?_
    simp only [Triple.avg,Pi.single_apply]
    positivity
  have f := average μ (fun _ => 1)
  norm_num [Triple.avg] at f
  simpa using f.trans h.2

def entropy {ι : Type} [Fintype ι] (p : ι → ℝ) := ∑ i, negMulLog (p i)

lemma entropy_eq {ι : Type} [Fintype ι] (p : ι → ℝ) :
    entropy p = -∑ i, p i * log (p i) := by
  simp [entropy,negMulLog,sum_neg_distrib]

structure Peak (m : ℕ) where
  μ : Triple m → ℝ
  prob : μ ∈ simplex (Triple m)
  maximal : ∀ ν ∈ simplex (Triple m), entropy (marginal ν) ≤ entropy (marginal μ)

theorem exists_peak (hm : 0 < m) : Nonempty (Peak m) := by
  let e := Triple.first (⟨0,hm⟩ : Fin m)
  obtain ⟨μ,h,h'⟩ := (simplex_compact (Triple m)).exists_isMaxOn
    ⟨_,simplex_point e⟩
    (f := fun μ => entropy (marginal μ)) (by unfold entropy marginal; fun_prop)
  exact ⟨μ,h,fun _ hk => h' hk⟩

namespace Peak
variable (P : Peak m)

def p := marginal P.μ
def H := entropy P.p
def K := exp P.H

lemma nonneg (i : Fin m) : 0 ≤ P.p i := (marginal_mem P.prob).1 _
lemma total : ∑ i, P.p i = 1 := (marginal_mem P.prob).2
lemma positive : 0 < P.K := exp_pos _
lemma sum_log : ∑ i, P.p i * log (P.p i) = -P.H := by rw [H,entropy_eq,neg_neg]

lemma mean : ∑ i, P.p i * (i.val:ℝ) = ((m:ℝ)-1)/3 := by
  rw [p,average]
  have h (e : Triple m) : e.avg (fun i => (i.val:ℝ)) = ((m:ℝ)-1)/3 := by
    have h := congrArg Nat.cast (α := ℕ) (β := ℝ) e.total
    push_cast [Nat.cast_sub (show 1 ≤ m by have := e.a.isLt; omega)] at h
    exact congrArg (· / 3) h
  simp only [h,← sum_mul,P.prob.2,one_mul]

end Peak
end
end Shannon.Dyad
