module

public import Shannon.AdmLinear

@[expose] public section

/-!
# Arithmetic for projected trees

The reference numbers for signed and four-letter gates range over
two separate tables. Only verified lower forms are supplied to this
interpreter. For each fixed choice of the free weights the resulting
real prices are honest lower estimates.
-/
namespace Shannon.Adm.Partition
open Tensor AdmCircuit Linear

def basic : Four Linear :=
  let o := one
  let z := zero
  ⟨coord ⟨o,z,z,z⟩,coord ⟨z,o,z,z⟩,coord ⟨z,z,o,z⟩,coord ⟨z,z,z,o⟩⟩

def fixed (v : Tr Term) : Tr Linear := ⟨scalar v.a,scalar v.b,scalar v.c⟩

def Models3 (y : ℕ → ℝ) (p : Tr Linear) (f : Four ℝ → Tr ℝ) :=
  Represents y p.a (fun x => (f x).a) ∧ Represents y p.b (fun x => (f x).b) ∧
  Represents y p.c (fun x => (f x).c)

def Models4 (y : ℕ → ℝ) (p : Four Linear) (f : Four ℝ → Four ℝ) :=
  Represents y p.a (fun x => (f x).a) ∧ Represents y p.b (fun x => (f x).b) ∧
  Represents y p.c (fun x => (f x).c) ∧ Represents y p.d (fun x => (f x).d)

variable {V : Global adm} {y : ℕ → ℝ} {p : Tr Linear} {f : Four ℝ → Tr ℝ}
    {u : Four Linear} {g : Four ℝ → Four ℝ}

lemma basis_ok : Models4 y basic id := by
  have e : OK y zero 0 := zero_ok
  have h : OK y one 1 := one_ok
  exact ⟨⟨0,⟨1,0,0,0⟩,e,⟨h,e,e,e⟩,fun x _ => by simp [dot4]⟩,
    ⟨0,⟨0,1,0,0⟩,e,⟨e,h,e,e⟩,fun x _ => by simp [dot4]⟩,
    ⟨0,⟨0,0,1,0⟩,e,⟨e,e,h,e⟩,fun x _ => by simp [dot4]⟩,
    ⟨0,⟨0,0,0,1⟩,e,⟨e,e,e,h⟩,fun x _ => by simp [dot4]⟩⟩

lemma fixed_ok {v : Tr Term} {a : Tr ℝ} (h : Tracks y v a) :
    Models3 y (fixed v) (fun _ => a) :=
  ⟨Represents.scalar h.1,Represents.scalar h.2.1,Represents.scalar h.2.2⟩

lemma Models4.head (h : Models4 y u g) :
    Models3 y (Partition.head u) (fun x => Partition.head (g x)) := ⟨h.1,h.2.1,h.2.2.1⟩

lemma Models4.vec (h : Models4 y u g) (i : Corner) :
    Represents y (u.vec i) (fun x => (g x).vec i) := by
  obtain ⟨a,b,c,d⟩ := h
  fin_cases i <;> assumption

lemma Models3.vec (h : Models3 y p f) (i : Sign) :
    Represents y (Partition.vec p i) (fun x => Partition.vec (f x) i) := by
  obtain ⟨a,b,c⟩ := h
  fin_cases i <;> assumption

lemma Models3.swap (h : Models3 y p f) : Models3 y p.swap (fun x => (f x).swap) :=
  ⟨h.1,h.2.2,h.2.1⟩

structure Bank (τ : Type) where
  signed : ℕ → Tr τ
  even : ℕ → Four τ

def Good (V : Global adm) (y : ℕ → ℝ) (B : Bank Term) :=
  (∀ i, Supports V y (B.signed i)) ∧ (∀ i, Major V y (B.even i))

def Correct (V : Global adm) (y : ℕ → ℝ) (B : Bank Term) (D : Bank ℝ) :=
  (∀ i, Tracks y (B.signed i) (D.signed i) ∧ Lower V (D.signed i)) ∧
  (∀ i, Trace4 y (B.even i) (D.even i) ∧ Minor V (D.even i))

def Bank.prices (B : Bank Term) : Prices Linear :=
  ⟨(·+·),
    fun i a b => let h := B.signed i
                 scale h.b a + scale h.a b,
    fun i a b c => let h := B.signed i
                   scale h.a a + scale h.b b + scale h.c c,
    fun i a b c d => let h := B.even i
                     scale h.a a + scale h.b b + scale h.c c + scale h.d d⟩

noncomputable def Bank.real (D : Bank ℝ) : Prices ℝ :=
  ⟨(·+·),
    fun i a b => let h := D.signed i
                 h.b*a + h.a*b,
    fun i a b c => let h := D.signed i
                   h.a*a + h.b*b + h.c*c,
    fun i a b c d => dot4 (D.even i) ⟨a,b,c,d⟩⟩

variable {B : Bank Term} {D : Bank ℝ}

lemma Good.choose (h : Good V y B) : ∃ D, Correct V y B D := by
  obtain ⟨a,b⟩ := h
  unfold Supports at a
  unfold Major at b
  choose s hs using a
  choose m hm using b
  exact ⟨⟨s,m⟩,hs,hm⟩

lemma Correct.honest (h : Correct V y B D) : Honest V D.real := by
  constructor
  · exact fun _ _ ha hb => ⟨add_nonneg ha hb,le_rfl⟩
  · intro i a b ha hb
    obtain ⟨p,q,r⟩ := nn₃ (h.1 i).1
    exact ⟨add_nonneg (mul_nonneg q ha) (mul_nonneg p hb), (h.1 i).2.binary p q r ha hb⟩
  · intro i a b c ha hb hc
    obtain ⟨p,q,r⟩ := nn₃ (h.1 i).1
    exact ⟨add_nonneg (add_nonneg (mul_nonneg p ha) (mul_nonneg q hb)) (mul_nonneg r hc),
      (h.1 i).2.closed p q r ha hb hc⟩
  · intro i a b c d ha hb hc hd
    exact ⟨dot4_nn (h.2 i).1.nn ⟨ha,hb,hc,hd⟩,(h.2 i).2 a b c d ha hb hc hd⟩

lemma Correct.run (hy : Box y) (h : Correct V y B D)
    {v : ℕ → Linear} {w : Four ℝ → ℕ → ℝ}
    (l : ∀ i, Represents y (v i) (fun x => w x i)) (t : Tree) :
    Represents y (t.run B.prices v) (fun x => t.run D.real (w x)) := by
  induction t with
  | leaf i => exact l i
  | pair s i a b ha hb =>
    cases s
    · exact ha.plus hy hb
    · have e := (h.1 i).1
      exact (ha.scale e.2.1).plus hy (hb.scale e.1)
  | tri i a b c ha hb hc =>
    have e := (h.1 i).1
    exact ((ha.scale e.1).plus hy (hb.scale e.2.1)).plus hy (hc.scale e.2.2)
  | quad i a b c d ha hb hc hd =>
    have e := (h.2 i).1
    exact (((ha.scale e.1).plus hy (hb.scale e.2.1)).plus hy (hc.scale e.2.2.1)).plus hy
      (hd.scale e.2.2.2)

end Shannon.Adm.Partition
