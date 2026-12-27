module

public import Shannon.AdmEuler
public import Shannon.AdmRates
public import Shannon.AdmDiscount

@[expose] public section

/-!
# Evaluating a finite Taylor sum on a supporting form

The control and the lower bound for the directional derivative may
come from different contacts. The fourth-letter estimate enters in
the transpose of the generator. Every truncation degree is sound.
-/

namespace Shannon.Adm.Partition
open Tensor AdmEvolution Finset

def act (l : Tr Term) (U W B C : Term) (p : Tr Term) : Tr Term :=
  ⟨add (prod p.b W) (prod (prod p.c l.a) U),
    add (prod (prod p.b B) U) (prod (prod p.c l.c) W),
    add (prod (prod p.b C) W) (prod (prod p.c l.b) U)⟩

def byTerm (z : Term) (p : Tr Term) : Tr Term :=
  ⟨prod z p.a,prod z p.b,prod z p.c⟩

def addRow (p q : Tr Term) : Tr Term := ⟨add p.a q.a,add p.b q.b,add p.c q.c⟩

def partialSum (tick : ℕ) (l : Tr Term) (U W B C : Term) (p : Tr Term) :
    ℕ → Tr Term × Tr Term
  | 0 => (p,p)
  | j+1 =>
    let (r,q) := partialSum tick l U W B C p j
    let r' := act l U W B C r
    let t := frac (tick^(j+1)) (grid^(j+1) * (j+1).factorial)
    (r',addRow q (byTerm t r'))

def evolve (tick n : ℕ) (l : Tr Term) (b c : DirectionPair) (p : Tr Term) : Tr Term :=
  byTerm (discount tick) (partialSum tick l b.left b.right c.alpha c.beta p n).2

variable {V : Global adm} {y : ℕ → ℝ}

noncomputable section
def scaled (z : ℝ) (p : Tr ℝ) : Tr ℝ := ⟨z*p.a,z*p.b,z*p.c⟩
def added (p q : Tr ℝ) : Tr ℝ := ⟨p.a+q.a,p.b+q.b,p.c+q.c⟩

lemma scaled_ok {p : Tr Term} {r : Tr ℝ} {z : Term} {s : ℝ}
    (hz : OK y z s) (hp : Tracks y p r) :
    Tracks y (byTerm z p) (scaled s r) :=
  ⟨hz.prod hp.1,hz.prod hp.2.1,hz.prod hp.2.2⟩

lemma added_ok {p q : Tr Term} {r t : Tr ℝ}
    (hy : Box y) (hp : Tracks y p r) (hq : Tracks y q t) :
    Tracks y (addRow p q) (added r t) :=
  ⟨hp.1.add hy hq.1,hp.2.1.add hy hq.2.1,hp.2.2.add hy hq.2.2⟩

lemma pairing_scaled (s : ℝ) (p X : Tr ℝ) : pairing (scaled s p) X = s*pairing p X := by
  simp only [scaled,pairing]
  ring

lemma pairing_added (p q X : Tr ℝ) : pairing (added p q) X = pairing p X + pairing q X := by
  simp only [added,pairing]
  ring

variable {l : Tr Term} {U W B C : Term} {p : Tr Term} {r : Tr ℝ}

lemma act_ok (d : Driver V) (hy : Box y)
    (hl : Tracks y l d.k)
    (hu : OK y U d.u) (hv : OK y W d.v)
    (ha : OK y B d.α) (hb : OK y C d.β)
    (hp : Tracks y p r) : Tracks y (act l U W B C p) (d.right r) :=
  ⟨(hp.2.1.prod hv).add hy ((hp.2.2.prod hl.1).prod hu),
    ((hp.2.1.prod ha).prod hu).add hy ((hp.2.2.prod hl.2.2).prod hv),
    ((hp.2.1.prod hb).prod hv).add hy ((hp.2.2.prod hl.2.1).prod hu)⟩

lemma partial_ok (d : Driver V) (tick : ℕ) (hy : Box y)
    (hl : Tracks y l d.k)
    (hu : OK y U d.u) (hv : OK y W d.v)
    (ha : OK y B d.α) (hb : OK y C d.β)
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

theorem evolve_ok {b c : DirectionPair} (hy : Box y) (tick n : ℕ)
    (hl : Edge V y l) (huv : Certified V y b) (hab : Certified V y c)
    (hp : Supports V y p) : Supports V y (evolve tick n l b c p) := by
  obtain ⟨u,v,_,_,hu,hv,_,_,hd,_⟩ := huv
  obtain ⟨_,_,α,β,_,_,ha,hb,_,hs⟩ := hab
  obtain ⟨k,hk,hK⟩ := hl
  let d : Driver V :=
    ⟨u,v,α,β,hu.1,hv.1,ha.1,hb.1,k,hk.1.1,hk.2.1.1,hk.2.2.1,hK,hd,hs⟩
  obtain ⟨r,hr,lo⟩ := hp
  have hr' : nonneg r := ⟨hr.1.1,hr.2.1.1,hr.2.2.1⟩
  obtain ⟨_,q,hq,he⟩ := partial_ok d tick hy hk hu hv ha hb hr n
  refine ⟨_,scaled_ok (discount_ok tick) hq,fun a b c h₁ h₂ h₃ => ?_⟩
  let X : Tr ℝ := ⟨a,b,c⟩
  let s := (tick:ℝ) / grid
  have hX : positive X := ⟨h₁,h₂,h₃⟩
  have ht : 0 ≤ s := by unfold s; positivity
  change pairing (scaled (Real.exp (-s)) q) X ≤ A V X.a X.b X.c
  rw [pairing_scaled,he]
  refine (mul_le_mul_of_nonneg_left (d.truncation_le hr' lo hX ht n)
    (Real.exp_pos (-s)).le).trans ?_
  rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

end
end Shannon.Adm.Partition
