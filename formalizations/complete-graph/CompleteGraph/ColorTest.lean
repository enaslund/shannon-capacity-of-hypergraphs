module

public import CompleteGraph.Columns

@[expose] public section

/-!
# The six terms of the projective-column test

In characteristic two the three contributions at the anchor sum to one.
With a repeated ordinary letter all the pairings vanish. With a repeated
anchor the two surviving pairings are equal.
-/

namespace Shannon.Complete.Trial
open ListPrice

variable {S : Type} {n : ℕ}

structure Lane (S : Type) where
  shape : S
  mark : Color
  row : Row → Color
  matrix : ℕ

def Lane.vec (l : Lane S) (long : S → Bool) (c : Color) : Vec :=
  act l.matrix (column (long l.shape) c)

def Lane.head (l : Lane S) (long : S → Bool) := l.vec long l.mark
def Lane.other (l : Lane S) (long : S → Bool) (i : Row) := l.vec long (l.row i)

def Valid (long : S → Bool) (l m r : Lane S) : Prop :=
  l.mark ≠ 0 ∧ m.mark ≠ 0 ∧ r.mark ≠ 0 ∧
  AtMark (l.head long) (m.head long) (r.head long) ∧
  ∀ i : Row, ValidRow (l.head long) (m.head long) (r.head long)
    (l.other long i) (m.other long i) (r.other long i)

instance (long : S → Bool) (l m r : Lane S) : Decidable (Valid long l m r) := by
  unfold Valid
  infer_instance

def value (z : Fin n) (p q r : Fin n → Vec) (i j k : Fin n) : E :=
  point E z i * yz (q j) (r k) + point E z j * xz (p i) (r k) +
    point E z k * xy (p i) (q j)

lemma value_diag {z : Fin n} {p q r : Fin n → Vec}
    (h : AtMark (p z) (q z) (r z)) : value z p q r z z z = 1 := by
  simp only [value,point,ite_true,h.1,h.2.1,h.2.2]
  decide

lemma value_anchor {z i : Fin n} {p q r : Fin n → Vec}
    (h : value z p q r i i i ≠ 0) : i = z := by
  by_contra e
  simp [value,point,e] at h

lemma value_support {z : Fin n} {p q r : Fin n → Vec}
    (h : ∀ i, i ≠ z → ValidRow (p z) (q z) (r z) (p i) (q i) (r i))
    (i j k : Fin n) (hv : value z p q r i j k ≠ 0) : K n i j k := by
  by_cases ij : i = j
  · subst j
    by_cases ik : i = k
    · exact Or.inl ⟨rfl,ik⟩
    by_cases e : i = z
    · subst i
      have h' := h k (Ne.symm ik)
      simp [value,point,Ne.symm ik,h'.2.2.2.2.2,E.twice] at hv
    · simp [value,point,e,(h i e).1] at hv
  by_cases jk : j = k
  · subst k
    by_cases e : j = z
    · subst j
      have h' := h i ij
      simp [value,point,ij,h'.2.2.2.1,E.twice] at hv
    · simp [value,point,e,(h j e).2.2.1] at hv
  by_cases ki : k = i
  · subst k
    by_cases e : i = z
    · subst i
      have h' := h j jk
      simp [value,point,jk,h'.2.2.2.2.1,E.twice] at hv
    · simp [value,point,e,(h i e).2.1] at hv
  exact Or.inr ⟨ij,jk,ki⟩

noncomputable section

/-- The only properties of a priced list used by the six-term test.
In the unequal-slot construction the three prices can differ. For
vertex weights, prices can also vary with the letter. -/
structure ColumnList (b : Bool) (u : Fin n → Color) where
  list : ListPrice E (Fin n)
  price : Fin n → ℝ
  nn : ∀ i, 0 ≤ price i
  high : ∀ v : Vec, (fun i => v.dot (column b (u i))) ∈ list.space 1
  low : ∀ i, u i ≠ 0 → point E i ∈ list.space (price i)

def standard {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (b : Bool) (u : Fin n → Color) : ColumnList b u :=
  ⟨basis ht ht1 b u,fun _ => t,fun _ => ht,high ht ht1 b u,basis_low ht ht1 b u⟩

variable (long : S → Bool) (z : Fin n) (u : Fin n → Row)

namespace Lane

def colors (l : Lane S) (i : Fin n) : Color := if i = z then l.mark else l.row (u i)
def vector (l : Lane S) (i : Fin n) : Vec := l.vec long (l.colors z u i)
abbrev Query (l : Lane S) := ColumnList (long l.shape) (l.colors z u)

variable (l : Lane S) (B : l.Query long z u)

def delta (e : l.mark ≠ 0) : Entry B.list :=
  ⟨point E z, B.price z,B.nn z,B.low z (by simp [colors,e])⟩

def component (i : ℕ) : Entry B.list :=
  ⟨fun j => (decode (l.matrix >>> i)).dot (column (long l.shape) (l.colors z u j)),
    1,zero_le_one,B.high _⟩

def left (e : l.mark ≠ 0) : Fin 6 → Entry B.list :=
  let x := l.component long z u B 0
  let y := l.component long z u B 6
  let b := l.delta long z u B e
  ![b,b,x,y,x,y]

def middle (e : l.mark ≠ 0) : Fin 6 → Entry B.list :=
  let x := l.component long z u B 0
  let y := l.component long z u B 6
  let b := l.delta long z u B e
  ![x,y,b,b,x,y]

def right (e : l.mark ≠ 0) : Fin 6 → Entry B.list :=
  let x := l.component long z u B 0
  let y := l.component long z u B 6
  let w := l.component long z u B 12
  let b := l.delta long z u B e
  ![x,w,x,y,b,b]

end Lane

variable {long} {l m r : Lane S}
    (A : l.Query long z u) (B : m.Query long z u) (C : r.Query long z u)

lemma expand (h : Valid long l m r) (i j k : Fin n) :
    ∑ a, (l.left long z u A h.1 a).f i * (m.middle long z u B h.2.1 a).f j *
      (r.right long z u C h.2.2.1 a).f k =
    value z (l.vector long z u) (m.vector long z u) (r.vector long z u) i j k := by
  simp [Fin.sum_univ_succ,Lane.left,Lane.middle,Lane.right,
    Lane.component,Lane.delta,value,xy,xz,yz,Lane.vector,Lane.vec,act]
  ring

def columnTest (h : Valid long l m r) {a b t : ℝ}
    (hl : A.price z ^ a = t) (hm : B.price z ^ a = t) (hr : C.price z ^ b = t) :
    TripleTest A.list B.list C.list z t a b where
  J := Fin 6
  l := l.left long z u A h.1
  m := m.middle long z u B h.2.1
  r := r.right long z u C h.2.2.1
  price := by
    intro i
    fin_cases i <;> simp [Lane.left,Lane.middle,Lane.right,Lane.delta,Lane.component,hl,hm,hr]
  diag := by
    rw [expand z u A B C h]
    apply value_diag
    simpa [Lane.vector,Lane.colors,Lane.head] using h.2.2.2.1
  support := by
    intro i j k
    rw [expand z u A B C h]
    apply value_support
    intro a ha
    simpa [Lane.vector,Lane.colors,Lane.other,Lane.head,ha] using h.2.2.2.2 (u a)
  anchor := by
    intro i
    rw [expand z u A B C h]
    exact value_anchor

def colorTest {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (h : Valid long l m r) :
    TripleTest (basis ht ht1 (long l.shape) (l.colors z u))
      (basis ht ht1 (long m.shape) (m.colors z u))
      (basis ht ht1 (long r.shape) (r.colors z u)) z t 1 1 :=
  columnTest z u (standard ht ht1 _ _) (standard ht ht1 _ _) (standard ht ht1 _ _) h
    (Real.rpow_one t) (Real.rpow_one t) (Real.rpow_one t)

end
end Shannon.Complete.Trial
