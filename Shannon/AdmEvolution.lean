module

public import Shannon.AdmEvolutionDef
public import Shannon.AdmEuler

@[expose] public section

/-!
# Soundness of the rational evolution

Each arithmetic term is bounded using the same vector of log prices.
The discount is rounded down by replacing exp(-s/N) by max(1-s/N,0)
before raising it to the N-th power. The time chosen by the certificate
is exact and need not approximate any particular real logarithm.
-/
namespace Shannon.AdmEvolution
open Tensor Adm AdmCircuit Finset

variable {V : Global adm} {y : ℕ → ℝ}

private lemma sq_ok {z : Term} {r : ℝ} (hz : Valid (costs y) z r) (n : ℕ) :
    Valid (costs y) (squarings z n) (r^(2^n)) := by
  induction n with
  | zero => simpa [squarings] using hz
  | succ n ih =>
    rw [squarings,pow_succ,pow_mul,sq]
    exact ih.prod ih

private lemma gp : 0 < grid := by unfold grid; positivity
private lemma sp : 0 < steps := by unfold steps; positivity

lemma discount_ok (tick : ℕ) :
    Valid (costs y) (discount tick) (Real.exp (-((tick:ℝ)/grid))) := by
  have hG : (0:ℝ) < grid := Nat.cast_pos.mpr gp
  have hN : (0:ℝ) < steps := Nat.cast_pos.mpr sp
  have e : Real.exp (-((tick:ℝ)/grid)) =
      (Real.exp (-((tick:ℝ)/grid) / steps)) ^ steps := by
    rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hN.ne']
  rw [e]
  unfold discount
  apply sq_ok
  refine (frac_ok (mul_pos gp sp)).weaken ?_
  by_cases h : tick ≤ grid * steps
  · refine le_trans ?_ (Real.add_one_le_exp _)
    rw [Nat.cast_sub h,Nat.cast_mul]
    exact le_of_eq (by field_simp; ring)
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero,zero_div]
  exact (Real.exp_pos _).le

noncomputable section
def scaled (z : ℝ) (p : Tr ℝ) : Tr ℝ := ⟨z*p.a,z*p.b,z*p.c⟩
def added (p q : Tr ℝ) : Tr ℝ := ⟨p.a+q.a,p.b+q.b,p.c+q.c⟩

lemma scaled_ok {p : Tr Term} {r : Tr ℝ} {z : Term} {s : ℝ}
    (hz : Valid (costs y) z s) (hp : Tracks y p r) :
    Tracks y (byTerm z p) (scaled s r) :=
  ⟨hz.prod hp.1,hz.prod hp.2.1,hz.prod hp.2.2⟩

lemma added_ok {p q : Tr Term} {r t : Tr ℝ}
    (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1) (hp : Tracks y p r) (hq : Tracks y q t) :
    Tracks y (addRow p q) (added r t) :=
  ⟨hp.1.add (nn hy) hq.1,hp.2.1.add (nn hy) hq.2.1,hp.2.2.add (nn hy) hq.2.2⟩

lemma pairing_scaled (s : ℝ) (p X : Tr ℝ) : pairing (scaled s p) X = s*pairing p X := by
  simp only [scaled,pairing]
  ring

lemma pairing_added (p q X : Tr ℝ) : pairing (added p q) X = pairing p X + pairing q X := by
  simp only [added,pairing]
  ring

variable {l U W B C : Term} {p : Tr Term} {r : Tr ℝ}

lemma act_ok (d : Driver V) (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1)
    (hl : Valid (costs y) l (lam V))
    (hu : Valid (costs y) U d.u) (hv : Valid (costs y) W d.v)
    (ha : Valid (costs y) B d.α) (hb : Valid (costs y) C d.β)
    (hp : Tracks y p r) : Tracks y (act l U W B C p) (d.right r) :=
  ⟨(hp.2.1.prod hv).add (nn hy) (hp.2.2.prod hu),
    ((hp.2.1.prod ha).prod hu).add (nn hy) ((hp.2.2.prod hl).prod hv),
    (hp.2.1.prod hb).prod hv⟩

lemma partial_ok (d : Driver V) (tick : ℕ) (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1)
    (hl : Valid (costs y) l (lam V))
    (hu : Valid (costs y) U d.u) (hv : Valid (costs y) W d.v)
    (ha : Valid (costs y) B d.α) (hb : Valid (costs y) C d.β)
    (hp : Tracks y p r) (n : ℕ) :
    Tracks y (partialSum tick l U W B C p n).1 (d.right^[n] r) ∧
      ∃ q, Tracks y (partialSum tick l U W B C p n).2 q ∧
        ∀ X, pairing q X = d.truncation r X ((tick:ℝ)/grid) n := by
  induction n with
  | zero =>
    exact ⟨hp,r,hp,by simp [Driver.truncation]⟩
  | succ n ih =>
    obtain ⟨h,q,hq,eq⟩ := ih
    have hi := act_ok d hy hl hu hv ha hb h
    have hw := frac_ok (y := y) (m := tick^(n+1))
      (mul_pos (pow_pos gp (n+1)) (Nat.factorial_pos (n+1)))
    rw [partialSum,Function.iterate_succ_apply']
    refine ⟨hi,_,added_ok hy hq (scaled_ok hw hi),fun X => ?_⟩
    rw [pairing_added,pairing_scaled,eq,Driver.truncation,Driver.truncation,
      sum_range_succ _ (n+1),Function.iterate_succ_apply']
    simp only [Nat.cast_pow,Nat.cast_mul,div_pow]
    ring

theorem evolve_ok {u v α β : ℝ} (tick : ℕ)
    (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1)
    (hl : Valid (costs y) l (lam V))
    (hu : Valid (costs y) U u) (hv : Valid (costs y) W v)
    (ha : Valid (costs y) B α) (hb : Valid (costs y) C β)
    (hd : direction V ![u,v] = 1)
    (hs : ∀ b c, 0 ≤ b → 0 ≤ c → α*b+β*c ≤ direction V ![b,c])
    (hp : Supports V y p) : Supports V y (evolve tick l U W B C p) := by
  let d : Driver V := ⟨u,v,α,β,hu.1,hv.1,ha.1,hb.1,hd,hs⟩
  obtain ⟨r,hr,lo⟩ := hp
  have hr' : nonneg r := ⟨hr.1.1,hr.2.1.1,hr.2.2.1⟩
  obtain ⟨_,q,hq,he⟩ := partial_ok d tick hy hl hu hv ha hb hr 44
  refine ⟨_,scaled_ok (discount_ok tick) hq,fun a b c h₁ h₂ h₃ => ?_⟩
  let X : Tr ℝ := ⟨a,b,c⟩
  let s := (tick:ℝ) / grid
  have hX : positive X := ⟨h₁,h₂,h₃⟩
  have ht : 0 ≤ s := by unfold s; positivity
  change pairing (scaled (Real.exp (-s)) q) X ≤ A V X.a X.b X.c
  rw [pairing_scaled,he]
  refine (mul_le_mul_of_nonneg_left (d.truncation_le hr' lo hX ht 44)
    (Real.exp_pos (-s)).le).trans ?_
  rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

end
end Shannon.AdmEvolution
