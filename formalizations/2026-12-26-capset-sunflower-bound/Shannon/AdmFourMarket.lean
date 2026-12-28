module

public import Shannon.AdmFourBook

@[expose] public section

/-!
# Contacts on the four cells

The first two letters are exchanged by reversing the order of the
two signed factors. Absent coordinates at a contact are set to zero.
-/
namespace Shannon.Adm.Partition
open Tensor AdmCircuit Linear Region

variable {V : Global adm} {y : ℕ → ℝ}

lemma Linear.Represents.one : Represents y 1 (fun _ => 1) :=
  Represents.scalar one_ok

def EvenUnit (V : Global adm) (y : ℕ → ℝ) (p : Four Term) :=
  ∃ a, Trace4 y p a ∧ Nonneg a.vec ∧ evenModel.price V a.vec = 1

def evenLabels (i : ℕ) : List Corner :=
  if i < 4 then [Fin.ofNat 4 i] else [0,1,2,3]

def evenSide (p : Four Term) (i : ℕ) : Linear :=
  if i < 4 then scalar (p.vec (Fin.ofNat 4 i)) else 1

lemma evenFiber {p : Four Term} (hp : EvenUnit V y p) :
    Fiber V y evenRel evenLabels (evenSide p) := by
  obtain ⟨a,ha,h,e⟩ := hp
  have c := whole _ _ h e
  refine ⟨_,fun i => if i < 4 then a.vec (Fin.ofNat 4 i) else 1,c.1,
    fun _ _ _ ht => ht, fun i => ?_⟩
  simp only [evenLabels,evenSide]
  split
  · refine ⟨singleton _ _ h _,Represents.scalar ?_⟩
    obtain ⟨r,s,t,u⟩ := ha
    generalize Fin.ofNat 4 i = j
    fin_cases j <;> assumption
  · refine ⟨c.2.weaken ?_,Represents.one⟩
    intro j _
    fin_cases j <;> decide

def EvenTable.admits (t : EvenTable) (r : EvenRef) : Prop :=
  0 < total r.p ∧ ∀ i, r.p.vec i = 0 ∨ lookup t.keys (r.index.vec i) = some (r.p,i)

instance (t : EvenTable) (r : EvenRef) : Decidable (t.admits r) := by
  unfold EvenTable.admits
  infer_instance

def Book.evenPair (s : Book) (r : EvenRef) (i : Corner) : Term × Term :=
  if r.p.vec i = 0 then (zero,zero) else
  let j := s.keys.length + 3 + r.index.vec i
  (atVar s.hints j,prod (frac (r.p.vec i) (total r.p)) (atInv s.hints j))

def fourOf {τ : Type} (f : Corner → τ) : Four τ := ⟨f 0,f 1,f 2,f 3⟩

def pickEven {τ : Type} (a : Four τ) (i : ℕ) := if i%2 = 1 then a.flip else a

def Book.four (s : Book) (t : EvenTable) (i : ℕ) : Four Term × Four Term :=
  let r := (lookup t.quads (i/2)).getD ⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩
  if t.admits r then
    (pickEven (fourOf fun j => (s.evenPair r j).1) i,
     pickEven (fourOf fun j => (s.evenPair r j).2) i)
  else
    let x := Four.mk one zero zero zero
    (x,x)

variable {s : Book} {f : Family} {g : PlusFamily} {t : EvenTable}

lemma Major.choose {q : Four Term} (h : Major V y q) (i : ℕ) : Major V y (pickEven q i) := by
  unfold pickEven
  split
  · exact h.flip
  · exact h

lemma EvenUnit.choose {q : Four Term} (h : EvenUnit V y q) (i : ℕ) :
    EvenUnit V y (pickEven q i) := by
  unfold pickEven
  split
  · obtain ⟨a,⟨r,t,u,v⟩,_,e⟩ := h
    have q : Trace4 y q.flip a.flip := ⟨t,r,u,v⟩
    exact ⟨a.flip,q,q.nn.vec,(K_swap V a.b a.a a.c a.d).trans e⟩
  · exact h

lemma Live.evenPair (h : Live V s y f) (c : h.Corners t g)
    {r : EvenRef} (hr : t.admits r) (i : Corner) :
    OK y (s.evenPair r i).1 (g r.p i) ∧
    OK y (s.evenPair r i).2 (prob r.p i / g r.p i) := by
  simp only [EvenTable.admits,lookup_eq] at hr
  unfold Book.evenPair
  split
  next he =>
    have hz : prob r.p i = 0 := by simp [prob,he]
    rw [(c.hg _ hr.1).zero i hz,hz,zero_div]
    exact ⟨zero_ok,zero_ok⟩
  next he =>
    obtain ⟨a,b⟩ := h.evenSlot c ((hr.2 i).resolve_left he)
    rw [div_eq_mul_inv]
    exact ⟨a,(frac_ok hr.1).prod b⟩

lemma Live.even (h : Live V s y f) (c : h.Corners t g) (i : ℕ) :
    EvenUnit V y (s.four t i).1 ∧ Major V y (s.four t i).2 := by
  unfold Book.four
  dsimp only
  split
  next hr =>
    let r : EvenRef := (lookup t.quads (i/2)).getD ⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩
    obtain ⟨a,e⟩ := h.evenPair c hr 0
    obtain ⟨b,k⟩ := h.evenPair c hr 1
    obtain ⟨c₀,l⟩ := h.evenPair c hr 2
    obtain ⟨d,m⟩ := h.evenPair c hr 3
    have hc := c.hg _ hr.1
    have ht : Trace4 y (fourOf fun j => (s.evenPair r j).1) (fourOf (g r.p)) := ⟨a,b,c₀,d⟩
    refine ⟨EvenUnit.choose ⟨_,ht,ht.nn.vec,?_⟩ i,
      Major.choose ⟨fourOf (fun j => prob r.p j / g r.p j),⟨e,k,l,m⟩,?_⟩ i⟩
    · rw [show (fourOf (g r.p)).vec = g r.p by funext j; fin_cases j <;> rfl]
      exact hc.unit
    · intro x y z w hx hy hz hw
      have he := hc.support ![x,y,z,w] (by intro j; fin_cases j <;> assumption)
      simpa [K,fourOf,Fin.sum_univ_succ,div_mul_eq_mul_div,add_assoc] using he
  · let q := Four.mk one zero zero zero
    have ht : Trace4 y q ⟨1,0,0,0⟩ :=
      ⟨one_ok,zero_ok,zero_ok,zero_ok⟩
    refine ⟨⟨_,ht,ht.nn.vec,?_⟩,⟨_,ht,?_⟩⟩
    · refine ((evenModel.upper V ht.nn.vec).trans ?_).antisymm (evenModel.lower V ![1,0,0,0] 0)
      simp [Four.vec,Fin.sum_univ_succ]
    · intro a b c d _ _ _ _
      simp only [one_mul,zero_mul,add_zero]
      exact evenModel.lower V ![a,b,c,d] 0

end Shannon.Adm.Partition
