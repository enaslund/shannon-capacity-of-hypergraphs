module

public import Shannon.AdmFullContacts
public import Shannon.AdmDirections

@[expose] public section

/-!
# Choosing signed directions and lower forms independently

Every entry supplies a point of directional price one and a lower
linear form for the directional price. An evolution may use the point
from one entry and the form from another. The two axial choices come
from λ and ν. The remaining choices use contact frequencies whose
central coordinate is zero.
-/
namespace Shannon.Adm.Full

open Tensor AdmCircuit Program

structure DirectionPair where
  left : Term
  right : Term
  alpha : Term
  beta : Term

def Certified (V : Global adm) (y : ℕ → ℝ) (d : DirectionPair) : Prop :=
  ∃ u v a b : ℝ,
    Valid (costs y) d.left u ∧ Valid (costs y) d.right v ∧
    Valid (costs y) d.alpha a ∧ Valid (costs y) d.beta b ∧
    direction V ![u,v] = 1 ∧
    ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → a*r + b*s ≤ direction V ![r,s]

variable {V : Global adm} {f : Family} {y : ℕ → ℝ}

def axial (x : Hint) : DirectionPair := ⟨atInv x 0,zero,atVar x 0,zero⟩
def diagonal (x : Hint) : DirectionPair :=
  let h := prod (frac 1 2) (atVar x 1)
  ⟨atInv x 1,atInv x 1,h,h⟩

lemma axial_ok (hf : Realized V f) (x : Hint) :
    Certified V (weights V f) (axial x) := by
  refine ⟨(lam V)⁻¹,0,lam V,0,inv_ok hf x 0,Cube.zero_valid,var_ok hf x 0,
    Cube.zero_valid,?_,?_⟩
  · have h := dir_scale V zero_le_one (le_refl 0) (inv_nonneg.mpr (lam_pos V).le)
    rw [mul_one,mul_zero,dir_axis,inv_mul_cancel₀ (lam_pos V).ne'] at h
    exact h
  · intro r s hr hs
    simpa using dir_left V hr hs

lemma diagonal_ok (hf : Realized V f) (x : Hint) :
    Certified V (weights V f) (diagonal x) := by
  have hp := frac_ok (y := weights V f) (m := 1) (d := 2) (by decide)
  norm_num at hp
  have h : Valid (costs (weights V f)) (prod (frac 1 2) (atVar x 1)) (1/2*nu V) :=
    hp.prod (var_ok hf x 1)
  refine ⟨(nu V)⁻¹,(nu V)⁻¹,1/2*nu V,1/2*nu V,inv_ok hf x 1,inv_ok hf x 1,h,h,?_,?_⟩
  · have he := dir_scale V zero_le_one zero_le_one (inv_nonneg.mpr (nu_pos V).le)
    rw [mul_one,dir_diag,inv_mul_cancel₀ (nu_pos V).ne'] at he
    exact he
  · intro r s hr hs
    linarith only [dir_average V hr hs]

def ctl (x : Hint) (k : ℕ) := prod (frac 2 1) (atVar x (k+3))
def rate (x : Hint) (p : Frequency) (i : Fin 3) (k : ℕ) :=
  prod (frac (p.raw i) (2*p.total)) (atInv x (k+3))

lemma directional_slot (hf : Realized V f) (x : Hint) {p : Frequency}
    (ht : 0 < p.total) (hp : p.a = 0) {k : ℕ} {i : Fin 3}
    (hs : slots[k]? = some (p,i)) :
    Valid (costs (weights V f)) (ctl x k) (f p i) ∧
    Valid (costs (weights V f)) (rate x p i k) (p.prob i / f p i) := by
  obtain ⟨hu,hv⟩ := slot_ok hf x hs
  simp only [amount,hp,↓reduceIte] at hu hv
  constructor
  · have h := (frac_ok (m := 2) (d := 1) (by decide)).prod hu
    norm_num at h
    rw [show (2:ℝ)*(f p i/2) = f p i by ring] at h
    exact h
  · have h := (frac_ok (m := p.raw i) (d := 2*p.total) (by positivity)).prod hv
    have he : ((p.raw i:ℝ)/((2*p.total:ℕ):ℝ)) * (f p i/2)⁻¹ = p.prob i / f p i := by
      simp only [Frequency.prob,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv,mul_inv_rev,
        inv_inv]
      ring
    rw [he] at h
    exact h

def atContact (x : Hint) (r : Ref) : DirectionPair :=
  ⟨ctl x r.off,ctl x (r.off+1),rate x r.p 1 r.off,rate x r.p 2 (r.off+1)⟩

lemma atContact_ok (hf : Realized V f) (x : Hint) {r : Ref} (hr : r.directional) :
    Certified V (weights V f) (atContact x r) := by
  obtain ⟨ht,hp,h₁,h₂⟩ := hr
  obtain ⟨hu,ha⟩ := directional_slot hf x ht hp h₁
  obtain ⟨hv,hb⟩ := directional_slot hf x ht hp h₂
  have hc := hf r.p ht
  simp only [IsContact,hp,↓reduceIte] at hc
  refine ⟨_,_,_,_,hu,hv,ha,hb,hc.2.unit,?_⟩
  intro b c hb hc'
  have h := hc.2.support ![b,c] (by intro i; fin_cases i <;> assumption)
  simpa [Fin.sum_univ_succ,div_mul_eq_mul_div] using h

def DirectionPair.swap (d : DirectionPair) : DirectionPair :=
  ⟨d.right,d.left,d.beta,d.alpha⟩

lemma Certified.swap {d : DirectionPair} (h : Certified V y d) :
    Certified V y d.swap := by
  obtain ⟨u,v,a,b,hu,hv,ha,hb,hd,hs⟩ := h
  refine ⟨v,u,b,a,hv,hu,hb,ha,(dir_swap V v u).trans hd,?_⟩
  intro r s hr hs'
  rw [add_comm,dir_swap V r s]
  exact hs s r hs' hr

def directionalRefs : List Ref :=
  ((List.range frequencies.length).map ref).filter (fun r => r.p.a == 0)

def basis (x : Hint) : ℕ → DirectionPair
  | 0 => axial x
  | 1 => diagonal x
  | i+2 =>
    let r := directionalRefs[i]?.getD (ref 0)
    if r.directional then atContact x r else axial x

def select (x : Hint) (i : ℕ) :=
  let d := basis x (i/2)
  if i%2 = 0 then d else d.swap

lemma basis_ok (hf : Realized V f) (x : Hint) (i : ℕ) :
    Certified V (weights V f) (basis x i) := by
  match i with
  | 0 => exact axial_ok hf x
  | 1 => exact diagonal_ok hf x
  | i+2 =>
    rw [basis]
    split
    next h => exact atContact_ok hf x h
    next => exact axial_ok hf x

lemma select_ok (hf : Realized V f) (x : Hint) (i : ℕ) :
    Certified V (weights V f) (select x i) := by
  unfold select
  split
  · exact basis_ok hf x _
  · exact (basis_ok hf x _).swap

def directionForm (d : DirectionPair) : Tr Term := ⟨one,d.alpha,d.beta⟩

lemma Certified.form {d : DirectionPair} (h : Certified V y d) :
    Supports V y (directionForm d) := by
  obtain ⟨_,_,a,b,_,_,ha,hb,_,hs⟩ := h
  refine ⟨⟨1,a,b⟩,⟨one_ok,ha,hb⟩,?_⟩
  intro r s t hr hs' ht
  have h' := (hs _ _ hs'.le ht.le).trans (dir_le V _ hr.le)
  change a*s + b*t ≤ A V r s t - r at h'
  change 1*r + a*s + b*t ≤ _
  linarith only [h']

end Shannon.Adm.Full
