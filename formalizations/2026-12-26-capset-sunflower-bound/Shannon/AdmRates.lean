module

public import Shannon.AdmBook

@[expose] public section

/-!
# Independent choices of a direction and a rate

The two canonical directions and any number of contacts on the
directional unit ball share the slots in a book.
-/
namespace Shannon.Adm.Partition
open Tensor AdmCircuit

structure DirectionPair where
  left : Term
  right : Term
  alpha : Term
  beta : Term

def Certified (V : Global adm) (y : ℕ → ℝ) (d : DirectionPair) : Prop :=
  ∃ u v a b : ℝ,
    OK y d.left u ∧ OK y d.right v ∧
    OK y d.alpha a ∧ OK y d.beta b ∧
    direction V ![u,v] = 1 ∧
    ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → a*r + b*s ≤ direction V ![r,s]

variable {V : Global adm} {f : Family} {y : ℕ → ℝ}

def axial (x : Hint) : DirectionPair := ⟨atInv x 0,zero,atVar x 0,zero⟩
def diagonal (x : Hint) : DirectionPair :=
  let h := prod (frac 1 2) (atVar x 1)
  ⟨atInv x 1,atInv x 1,h,h⟩

def ctl (x : Hint) (k : ℕ) := prod (frac 2 1) (atVar x (k+3))
def rate (x : Hint) (p : Frequency) (i : Fin 3) (k : ℕ) :=
  prod (frac (p.raw i) (2*p.total)) (atInv x (k+3))

def atContact (x : Hint) (r : Ref) : DirectionPair :=
  ⟨ctl x r.off,ctl x (r.off+1),rate x r.p 1 r.off,rate x r.p 2 (r.off+1)⟩

def DirectionPair.swap (d : DirectionPair) : DirectionPair :=
  ⟨d.right,d.left,d.beta,d.alpha⟩

lemma Certified.swap {d : DirectionPair} (h : Certified V y d) :
    Certified V y d.swap := by
  obtain ⟨u,v,a,b,hu,hv,ha,hb,hd,hs⟩ := h
  refine ⟨v,u,b,a,hv,hu,hb,ha,(dir_swap V v u).trans hd,?_⟩
  intro r s hr hs'
  rw [add_comm,dir_swap V r s]
  exact hs s r hs' hr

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

def Book.directional (s : Book) (r : Ref) : Prop :=
  0 < r.p.total ∧ r.p.a = 0 ∧
  lookup s.keys r.off = some (r.p,1) ∧ lookup s.keys (r.off+1) = some (r.p,2)

instance (s : Book) (r : Ref) : Decidable (s.directional r) := by
  unfold Book.directional
  infer_instance

def Book.rate (s : Book) : ℕ → DirectionPair
  | 0 => axial s.hints
  | 1 => diagonal s.hints
  | i+2 =>
    let r := (lookup s.dirs i).getD ⟨⟨0,0,0⟩,0⟩
    if s.directional r then atContact s.hints r else axial s.hints

def Book.select (s : Book) (i : ℕ) : DirectionPair :=
  if i%2 = 0 then s.rate (i/2) else (s.rate (i/2)).swap

variable {V : Global adm} {s : Book} {y : ℕ → ℝ} {f : Family}

lemma Live.lam (h : Live V s y f) : OK y (atVar s.hints 0) (Adm.lam V) := by
  have e := h.var 0
  rw [market] at e
  exact e

lemma Live.endpoint (h : Live V s y f) : Supports V y (onEnd s.hints) := by
  have hl := h.inv 0
  rw [market] at hl
  have half := frac_ok (y := y) (m := 1) (n := 2) (by decide)
  norm_num at half
  refine ⟨_,?_,lower_end V⟩
  rw [show 1/(2*Adm.lam V) = 1/2*(Adm.lam V)⁻¹ by ring]
  exact ⟨half.prod hl,half,half⟩

lemma Live.axial (h : Live V s y f) : Certified V y (axial s.hints) := by
  have hl := h.inv 0
  rw [market] at hl
  refine ⟨(Adm.lam V)⁻¹,0,Adm.lam V,0,hl,zero_ok,h.lam,zero_ok,?_,?_⟩
  · have e := dir_scale V zero_le_one (le_refl 0) (inv_nonneg.mpr (lam_pos V).le)
    rw [mul_one,mul_zero,dir_axis,inv_mul_cancel₀ (lam_pos V).ne'] at e
    exact e
  · intro r s hr hs
    simpa using dir_left V hr hs

lemma Live.diagonal (h : Live V s y f) : Certified V y (diagonal s.hints) := by
  have a := h.var 1
  have b := h.inv 1
  rw [market] at a b
  have hp := frac_ok (y := y) (m := 1) (n := 2) (by decide)
  norm_num at hp
  have k := hp.prod a
  refine ⟨(nu V)⁻¹,(nu V)⁻¹,1/2*nu V,1/2*nu V,b,b,k,k,?_,?_⟩
  · have he := dir_scale V zero_le_one zero_le_one (inv_nonneg.mpr (nu_pos V).le)
    rw [mul_one,dir_diag,inv_mul_cancel₀ (nu_pos V).ne'] at he
    exact he
  · intro r s hr hs
    linarith only [dir_average V hr hs]

lemma Live.directional_slot (h : Live V s y f) {p : Frequency}
    (ht : 0 < p.total) (hp : p.a = 0) {k : ℕ} {i : Fin 3}
    (hs : s.keys[k]? = some (p,i)) :
    OK y (ctl s.hints k) (f p i) ∧ OK y (Partition.rate s.hints p i k) (p.prob i / f p i) := by
  obtain ⟨hu,hv⟩ := h.slot hs
  simp only [amount,hp,↓reduceIte] at hu hv
  constructor
  · have t := (frac_ok (m := 2) (n := 1) (by decide)).prod hu
    norm_num at t
    rw [show (2:ℝ)*(f p i/2) = f p i by ring] at t
    exact t
  · have t := (frac_ok (m := p.raw i) (n := 2*p.total) (by positivity)).prod hv
    have he : ((p.raw i:ℝ)/((2*p.total:ℕ):ℝ)) * (f p i/2)⁻¹ = p.prob i / f p i := by
      simp only [Frequency.prob,Nat.cast_mul,Nat.cast_ofNat,div_eq_mul_inv,mul_inv_rev,
        inv_inv]
      ring
    rw [he] at t
    exact t

lemma Live.atRate (h : Live V s y f) {r : Ref} (hr : s.directional r) :
    Certified V y (atContact s.hints r) := by
  simp only [Book.directional,lookup_eq] at hr
  obtain ⟨ht,hp,h₁,h₂⟩ := hr
  obtain ⟨hu,ha⟩ := h.directional_slot ht hp h₁
  obtain ⟨hv,hb⟩ := h.directional_slot ht hp h₂
  have hc := h.hf r.p ht
  simp only [IsContact,hp,↓reduceIte] at hc
  refine ⟨_,_,_,_,hu,hv,ha,hb,hc.2.unit,?_⟩
  intro b c hb hc'
  have k := hc.2.support ![b,c] (by intro i; fin_cases i <;> assumption)
  simpa [Fin.sum_univ_succ,div_mul_eq_mul_div] using k

lemma Live.rate (h : Live V s y f) (i : ℕ) : Certified V y (s.rate i) := by
  match i with
  | 0 => exact h.axial
  | 1 => exact h.diagonal
  | i+2 =>
    rw [Book.rate]
    split
    next k => exact h.atRate k
    next => exact h.axial

lemma Live.select (h : Live V s y f) (i : ℕ) : Certified V y (s.select i) := by
  unfold Book.select
  split
  · exact h.rate _
  · exact (h.rate _).swap

end Shannon.Adm.Partition
