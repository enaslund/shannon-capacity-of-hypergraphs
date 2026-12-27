module

public import Shannon.AdmRotation
public import Shannon.AdmArithmetic

@[expose] public section

/-!
# Linear parts of arithmetic expressions

Retain the constant and linear coefficients in up to four free weights.
All higher degree terms are nonnegative. Each retained coefficient uses
the existing directed arithmetic for sums of monomials.
-/
namespace Shannon.Adm.Partition
open Tensor AdmCircuit

def head {τ : Type} (s : Four τ) : Tr τ := ⟨s.a,s.b,s.c⟩

def N3 (s : Tr ℝ) := 0 ≤ s.a ∧ 0 ≤ s.b ∧ 0 ≤ s.c
def N4 (s : Four ℝ) := 0 ≤ s.a ∧ 0 ≤ s.b ∧ 0 ≤ s.c ∧ 0 ≤ s.d

lemma N3.vec {x : Tr ℝ} (h : N3 x) : Nonneg (Partition.vec x) := by
  obtain ⟨a,b,c⟩ := h
  intro i
  fin_cases i <;> assumption

lemma N4.head {x : Four ℝ} (h : N4 x) : N3 (Partition.head x) :=
  ⟨h.1,h.2.1,h.2.2.1⟩

def Trace4 (y : ℕ → ℝ) (q : Four Term) (a : Four ℝ) : Prop :=
  OK y q.a a.a ∧ OK y q.b a.b ∧ OK y q.c a.c ∧ OK y q.d a.d

def Major (V : Global adm) (y : ℕ → ℝ) (q : Four Term) :=
  ∃ a, Trace4 y q a ∧ Minor V a

def Edge (V : Global adm) (y : ℕ → ℝ) (q : Tr Term) :=
  ∃ a, Tracks y q a ∧ Through V a

variable {V : Global adm} {y : ℕ → ℝ} {p q : Four Term} {a b : Four ℝ}

lemma nn₃ {v : Tr Term} {x : Tr ℝ} (h : Tracks y v x) : N3 x :=
  ⟨h.1.1,h.2.1.1,h.2.2.1⟩

lemma Trace4.nn (h : Trace4 y p a) : N4 a :=
  ⟨h.1.1,h.2.1.1,h.2.2.1.1,h.2.2.2.1⟩

lemma Major.flip (h : Major V y q) : Major V y q.flip := by
  obtain ⟨s,⟨u,v,w,t⟩,e⟩ := h
  exact ⟨s.flip,⟨v,u,w,t⟩,e.flip⟩

lemma Major.face (h : Major V y q) : Supports V y ⟨q.a,q.c,q.d⟩ := by
  obtain ⟨s,⟨u,_,w,t⟩,e⟩ := h
  exact ⟨_,⟨u,w,t⟩,e.face⟩

lemma Edge.major {r : Tr Term} (h : Edge V y r) :
    Major V y ⟨one,r.a,r.b,r.c⟩ := by
  obtain ⟨s,⟨u,v,w⟩,e⟩ := h
  exact ⟨_,⟨one_ok,u,v,w⟩,e.minor⟩

def mul (t u : Term) : Term :=
  if t.ref = 0 ∨ u.ref = 0 then zero else prod t u

lemma mul_ok {t u : Term} {r s : ℝ} (h : OK y t r) (g : OK y u s) :
    OK y (mul t u) (r*s) := by
  unfold mul
  split
  · exact zero_ok.weaken (mul_nonneg h.1 g.1)
  · exact h.prod g

def sum4 (p q : Four Term) : Four Term :=
  ⟨add p.a q.a,add p.b q.b,add p.c q.c,add p.d q.d⟩

def mul4 (u : Term) (p : Four Term) : Four Term :=
  ⟨mul u p.a,mul u p.b,mul u p.c,mul u p.d⟩

def null4 : Four Term := ⟨zero,zero,zero,zero⟩

noncomputable def plus4 (u v : Four ℝ) : Four ℝ :=
  ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩

noncomputable def scale4 (r : ℝ) (u : Four ℝ) : Four ℝ := ⟨r*u.a,r*u.b,r*u.c,r*u.d⟩

noncomputable def dot4 (p u : Four ℝ) := p.a*u.a+p.b*u.b+p.c*u.c+p.d*u.d

lemma dot4_nn (h : N4 a) (g : N4 b) : 0 ≤ dot4 a b :=
  add_nonneg (add_nonneg (add_nonneg (mul_nonneg h.1 g.1)
    (mul_nonneg h.2.1 g.2.1)) (mul_nonneg h.2.2.1 g.2.2.1)) (mul_nonneg h.2.2.2 g.2.2.2)

lemma dot4_plus (a b x : Four ℝ) : dot4 (plus4 a b) x = dot4 a x + dot4 b x := by
  simp only [dot4,plus4]
  ring

lemma dot4_mul (r : ℝ) (a x : Four ℝ) : dot4 (scale4 r a) x = r*dot4 a x := by
  simp only [dot4,scale4]
  ring

lemma Trace4.add (hy : Box y) (h : Trace4 y p a) (g : Trace4 y q b) :
    Trace4 y (sum4 p q) (plus4 a b) :=
  ⟨h.1.add hy g.1,h.2.1.add hy g.2.1,
   h.2.2.1.add hy g.2.2.1,h.2.2.2.add hy g.2.2.2⟩

lemma Trace4.mul {u : Term} {r : ℝ} (h : Trace4 y p a) (k : OK y u r) :
    Trace4 y (mul4 u p) (scale4 r a) :=
  ⟨mul_ok k h.1,mul_ok k h.2.1,mul_ok k h.2.2.1,mul_ok k h.2.2.2⟩

structure Linear where
  c : Term
  l : Four Term

namespace Linear

def scalar (t : Term) : Linear := ⟨t,null4⟩
def coord (t : Four Term) : Linear := ⟨zero,t⟩
def plus (p q : Linear) : Linear := ⟨add p.c q.c,sum4 p.l q.l⟩
def scale (t : Term) (p : Linear) : Linear := ⟨mul t p.c,mul4 t p.l⟩
def times (p q : Linear) : Linear :=
  ⟨mul p.c q.c,sum4 (mul4 p.c q.l) (mul4 q.c p.l)⟩

instance : Add Linear := ⟨plus⟩
instance : Mul Linear := ⟨times⟩
instance : Zero Linear := ⟨scalar zero⟩
instance : One Linear := ⟨scalar one⟩

abbrev Value := Four ℝ → ℝ

def Represents (y : ℕ → ℝ) (p : Linear) (f : Value) : Prop :=
  ∃ a : ℝ, ∃ u : Four ℝ, OK y p.c a ∧ Trace4 y p.l u ∧ ∀ x, N4 x → a + dot4 u x ≤ f x

variable {p q : Linear} {f g : Value}

lemma Represents.nonneg (h : Represents y p f) (x : Four ℝ) (hx : N4 x) :
    0 ≤ f x := by
  obtain ⟨_,_,a,b,e⟩ := h
  exact (add_nonneg a.1 (dot4_nn b.nn hx)).trans (e x hx)

lemma Represents.scalar {t : Term} {r : ℝ} (h : OK y t r) :
    Represents y (Linear.scalar t) (fun _ => r) := by
  exact ⟨r,⟨0,0,0,0⟩,h,⟨zero_ok,zero_ok,zero_ok,zero_ok⟩,
    fun x _ => by simp [dot4]⟩

lemma Represents.zero : Represents y 0 (fun _ => 0) := Represents.scalar zero_ok

lemma Represents.plus (hy : Box y) (h : Represents y p f) (k : Represents y q g) :
    Represents y (p+q) (fun x => f x + g x) := by
  obtain ⟨a,u,h₁,h₂,e⟩ := h
  obtain ⟨b,v,k₁,k₂,l⟩ := k
  refine ⟨_,_,h₁.add hy k₁,h₂.add hy k₂,fun x hx => ?_⟩
  rw [dot4_plus,add_add_add_comm]
  exact add_le_add (e _ hx) (l _ hx)

lemma Represents.scale {t : Term} {r : ℝ} (h : Represents y p f) (k : OK y t r) :
    Represents y (Linear.scale t p) (fun x => r*f x) := by
  obtain ⟨a,u,h₁,h₂,e⟩ := h
  refine ⟨_,_,mul_ok k h₁,h₂.mul k,fun x hx => ?_⟩
  rw [dot4_mul,← mul_add]
  exact mul_le_mul_of_nonneg_left (e _ hx) k.1

lemma Represents.times (hy : Box y) (h : Represents y p f) (k : Represents y q g) :
    Represents y (p*q) (fun x => f x * g x) := by
  obtain ⟨a,u,h₁,h₂,e⟩ := h
  obtain ⟨b,v,k₁,k₂,l⟩ := k
  refine ⟨_,_,mul_ok h₁ k₁,(k₂.mul h₁).add hy (h₂.mul k₁),fun x hx => ?_⟩
  have u₀ := dot4_nn h₂.nn hx
  have v₀ := dot4_nn k₂.nn hx
  rw [dot4_plus,dot4_mul,dot4_mul]
  refine le_trans ?_ (mul_le_mul (e _ hx) (l _ hx)
    (add_nonneg k₁.1 v₀) ((add_nonneg h₁.1 u₀).trans (e _ hx)))
  linarith only [mul_nonneg u₀ v₀]

lemma Represents.major (h : Represents y p f) (g : ∀ x, N4 x → f x ≤ K V x.a x.b x.c x.d) :
    Major V y p.l := by
  obtain ⟨a,u,h₁,h₂,e⟩ := h
  refine ⟨u,h₂,fun r s t w hr hs ht hw => ?_⟩
  have v : N4 ⟨r,s,t,w⟩ := ⟨hr,hs,ht,hw⟩
  exact (le_add_of_nonneg_left h₁.1).trans ((e _ v).trans (g _ v))

lemma Represents.supports (h : Represents y p f) (g : ∀ a b c, 0 < a → 0 < b → 0 < c →
    f ⟨a,b,c,0⟩ ≤ A V a b c) : Supports V y (head p.l) := by
  obtain ⟨a,u,h₁,h₂,e⟩ := h
  refine ⟨head u,⟨h₂.1,h₂.2.1,h₂.2.2.1⟩,fun r s t hr hs ht => ?_⟩
  have v : N4 ⟨r,s,t,0⟩ := ⟨hr.le,hs.le,ht.le,le_rfl⟩
  simpa only [dot4,head,mul_zero,add_zero] using
    (le_add_of_nonneg_left h₁.1).trans ((e _ v).trans (g _ _ _ hr hs ht))

end Linear
end Shannon.Adm.Partition
