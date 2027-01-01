module

public import CompleteGraph.ProfileTrees
public import CompleteGraph.ProfileBound

@[expose] public section

/-!
# Prices for the comparison trees

The labels of a product specify its contacts. Each quotient has a
selector giving a supporting functional or a single coordinate. The
order of selectors is preorder, ignoring ordinary sums. Both indices
and selectors use twelve bits. Truncation can only change the selected
comparison. The kernel checks the comparison actually selected.
-/

namespace Shannon.Complete.Profiles
open Tensor Target Flower Flower.Wide Flower.Mask Flower.Stream

def same (D : Axes) : Tree → Bool
  | .row [] => false
  | .row (x::l) => l.all (fun y => D.sorted y == D.sorted x)
  | .add t u | .ord t u => same D t && same D u
  | .signed t u v => same D t && same D u && same D v

structure Plan where
  axes : Axes
  tree : Tree

def Plan.check (p : Plan) :=
  Geometry.check p.axes.signs.length p.tree && same p.axes p.tree &&
    decide (∀ x ∈ p.tree.masks, x < p.axes.count)

structure Row where
  labels : ℕ
  selectors : ℕ

def factor (b : Book) (σ : ℕ → ℕ) : Factor → Quote
  | .bin i j => b.atPoint (σ i) .bin j
  | .tri i j => b.atPoint (σ i) .tri j

def monomial (b : Book) (σ : ℕ → ℕ) : List Factor → Quote
  | [] => 1
  | [a] => factor b σ a
  | a::c::l => factor b σ a * monomial b σ (c::l)

def triple (b : Book) (k : ℕ) (x y z : Quote) :=
  if k = 0 then x else if k = 1 then y else if k = 2 then z else b.tri (k-3) x y z

def size : Tree → ℕ
  | .row _ => 0
  | .add t u => size t + size u
  | .ord t u => 1 + size t + size u
  | .signed t u v => 1 + size t + size u + size v

def price (D : Axes) (b : Book) (σ : ℕ → ℕ) : Tree → ℕ → Quote
  | .row [],_ => .idle
  | .row (x::l),_ => Quote.ratio (l.length+1) 1 * monomial b σ (D.factors x)
  | .add t u,k => price D b σ t k + price D b σ u (k >>> (12*size t))
  | .ord t u,k => b.sun (k%4096) (price D b σ t (k >>> 12))
      (price D b σ u (k >>> (12*(1+size t))))
  | .signed t u v,k => triple b (k%4096) (price D b σ t (k >>> 12))
      (price D b σ u (k >>> (12*(1+size t))))
      (price D b σ v (k >>> (12*(1+size t+size u))))

def Plan.price (p : Plan) (b : Book) (r : Row) :=
  Profiles.price p.axes b (word 12 r.labels) p.tree r.selectors

namespace Table
variable {T : Graph} {b : Book} (M : Table T b) {x y z : ℝ} {a c d : Quote}

theorem sun (k : ℕ) (ha : M.Valid a x) (hc : M.Valid c y) :
    M.Valid (b.sun k a c) (S M.V x y) := by
  unfold Book.sun
  split
  · exact ha.mono (ordered.lower M.V ![x,y] 0)
  split
  · exact hc.mono (ordered.lower M.V ![x,y] 1)
  refine M.form .bin _ (u := ![x,y]) ?_
  change ∀ i : Fin 2, M.Valid (![a,c] i) (![x,y] i)
  intro i
  fin_cases i <;> assumption

theorem tri (k : ℕ) (ha : M.Valid a x) (hc : M.Valid c y) (hd : M.Valid d z) :
    M.Valid (triple b k a c d) (A M.V x y z) := by
  unfold triple
  split
  · exact ha.mono (signed.lower M.V ![x,y,z] 0)
  split
  · exact hc.mono (signed.lower M.V ![x,y,z] 1)
  split
  · exact hd.mono (signed.lower M.V ![x,y,z] 2)
  refine M.form .tri _ (u := ![x,y,z]) ?_
  change ∀ i : Fin 3, M.Valid (![a,c,d] i) (![x,y,z] i)
  intro i
  fin_cases i <;> assumption

variable (σ : ℕ → ℕ)

theorem factor_ok (e : Factor) : M.Valid (factor b σ e) (Axes.value M σ e) := by
  cases e <;> exact M.point _ _ _

theorem monomial_ok (l : List Factor) :
    M.Valid (monomial b σ l) (l.map (Axes.value M σ)).prod := by
  induction l with
  | nil => exact Quote.Valid.one
  | cons x l ih =>
    cases l with
    | nil => simpa [monomial] using M.factor_ok σ x
    | cons a l =>
      rw [monomial,List.map_cons,List.prod_cons]
      exact (M.factor_ok σ x).mul ih

theorem row_ok (D : Axes) (l : List ℕ) (k : ℕ) (h : same D (.row l)) :
    M.Valid (price D b σ (.row l) k) (l.map (Axes.weight M σ D)).sum := by
  cases l with
  | nil => contradiction
  | cons x l =>
    have eq : l.map (Axes.weight M σ D) = List.replicate l.length (Axes.weight M σ D x) := by
      have a : ∀ y ∈ l, Axes.weight M σ D y = Axes.weight M σ D x :=
        fun y hy => Axes.agree M σ (eq_of_beq (List.all_eq_true.mp h y hy))
      exact (List.map_congr_left a).trans List.map_const'
    rw [List.map_cons,eq,List.sum_cons,List.sum_replicate,nsmul_eq_mul,add_comm,
      ← add_one_mul,price]
    simpa only [Valid,Axes.weight,Nat.cast_add,Nat.cast_one] using
      (Quote.Valid.num (x := M.wallet) (l.length+1)).mul (M.monomial_ok σ (D.factors x))

theorem price_ok (D : Axes) (t : Tree) (k : ℕ) (h : same D t) :
    M.Valid (price D b σ t k) (t.eval M.V (Axes.weight M σ D)) := by
  induction t generalizing k with
  | row l => exact M.row_ok σ D l k h
  | add t u ht hu =>
    simp only [same,Bool.and_eq_true] at h
    rw [price,Tree.eval]
    exact (ht _ h.1).add (hu _ h.2)
  | ord t u ht hu =>
    simp only [same,Bool.and_eq_true] at h
    rw [price,Tree.eval]
    exact M.sun _ (ht _ h.1) (hu _ h.2)
  | signed t u v ht hu hv =>
    simp only [same,Bool.and_eq_true] at h
    rw [price,Tree.eval]
    exact M.tri _ (ht _ h.1.1) (hu _ h.1.2) (hv _ h.2)

theorem individual {p : Plan} (hp : p.check) (r : Row) : M.Valid (p.price b r) 1 := by
  simp only [Plan.check,Bool.and_eq_true,decide_eq_true_eq] at hp
  let σ := word 12 r.labels
  have a := Geometry.sound M.V (Axes.positive M σ p.axes) p.tree hp.1.1
  exact (M.price_ok σ p.axes _ _ hp.1.2).mono (Axes.bound M σ p.axes a hp.2)

end Table

def group (b : Book) (p : Plan) (l : List (ℕ × ℕ × Row)) := batch p.price b l

theorem group_ok {b : Book} {p : Plan} (hp : p.check) (l : List (ℕ × ℕ × Row)) :
    Proven b (group b p l) :=
  many (f := p.price) (fun M => M.individual hp) l

end Shannon.Complete.Profiles

namespace Shannon.Complete.Profiles
open Tensor Flower.Wide

/-- Both a normalized coordinate and the coefficient of its supporting
form are at most one. The last bit selects the coefficient. -/
def face (b : Book) (tag : ℕ) :=
  let i := tag/8
  let g := b.kind i
  let j := Panel.entry g (tag/2%4)
  if tag%2 = 0 then b.atPoint i g j else b.coeff i g j

theorem face_ok {b : Book} {T : Graph} (M : Table T b) (tag : ℕ) :
    M.Valid (face b tag) 1 := by
  unfold face
  dsimp only
  split
  · exact (M.point _ _ _).mono (M.le _ _ _)
  · exact (M.coeff _ _ _).mono (div_le_one_of_le₀ ((M.law _ _).le _) (M.pos _ _ _).le)

theorem faces {b : Book} (l : List (ℕ × ℕ × ℕ)) :
    Proven b (batch face b l) := many (f := face) face_ok l

end Shannon.Complete.Profiles
