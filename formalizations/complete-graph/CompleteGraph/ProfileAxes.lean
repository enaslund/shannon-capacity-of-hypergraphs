module

public import CompleteGraph.Profiles

@[expose] public section

/-!
# Products with different normalized weights

A word has a low block of ternary digits followed by a binary mask.
An active bit has weight at index 0 in the ordered alphabet.
Law indices are allowed to repeat. Sorting the factors lets a single
monomial stand for all words of the same composition in a sum.
-/

namespace Shannon.Complete.Profiles
open Tensor Target Region Flower Flower.Wide
open scoped NNReal

def bit (x : ℕ) : Fin 2 := if x.testBit 0 then 0 else 1
def trit (x : ℕ) : Fin 3 := Fin.ofNat 3 x

def Reads : ℕ → ℕ → ℕ → ℕ → Prop
  | 0,x,y,z => Mask.Reads x y z
  | n+1,x,y,z => Ak 2 (trit x) (trit y) (trit z) ∧ Reads n (x/3) (y/3) (z/3)

instance readsDec (n x y z : ℕ) : Decidable (Reads n x y z) :=
  match n with
  | 0 => inferInstanceAs (Decidable (Mask.Reads x y z))
  | m+1 => by
    rw [Reads]
    have := readsDec m (x/3) (y/3) (z/3)
    unfold Ak
    infer_instance

lemma diag (n x : ℕ) : Reads n x x x := by
  induction n generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ _ ih => exact ⟨.inl ⟨rfl,rfl⟩,ih _⟩

lemma bits {x y z : ℕ} (h : S2 (bit x) (bit y) (bit z))
    (e : Mask.Reads (x/2) (y/2) (z/2)) : Mask.Reads x y z := by
  have hz : ((x ||| y).testBit 0 = (y ||| z).testBit 0) ∧
      (y ||| z).testBit 0 = (z ||| x).testBit 0 := by
    simp only [bit,S2,Nat.testBit_or] at h ⊢
    cases hx : x.testBit 0 <;> cases hy : y.testBit 0 <;> cases hzz : z.testBit 0 <;>
      simp_all
  have ext {a c : ℕ} (ha : a.testBit 0 = c.testBit 0) (hb : a/2 = c/2) : a=c := by
    apply Nat.eq_of_testBit_eq
    rintro (_|i)
    · exact ha
    · rw [Nat.testBit_succ,Nat.testBit_succ,hb]
  exact ⟨ext hz.1 (by rw [Nat.or_div_two,Nat.or_div_two]; exact e.1),
    ext hz.2 (by rw [Nat.or_div_two,Nat.or_div_two]; exact e.2)⟩

inductive Factor where
  | bin (slot : ℕ) (j : Fin 2)
  | tri (slot : ℕ) (j : Fin 3)
  deriving DecidableEq

structure Axes where
  signs : List ℕ
  masks : List ℕ

namespace Axes

def labels : List ℕ → ℕ → List Factor
  | [], _ => []
  | i::l,x => .bin i (bit x) :: labels l (x/2)

def prepend (l : List ℕ) : List ℕ → ℕ → List Factor
  | [],x => labels l x
  | i::s,x => .tri i (trit x) :: prepend l s (x/3)

def factors (D : Axes) := prepend D.masks D.signs

def code : Factor → ℕ
  | .bin i j => 5*i + j
  | .tri i j => 5*i + 2 + j

def place (a : Factor) : List Factor → List Factor
  | [] => [a]
  | d :: l => if code a ≤ code d then a :: d :: l else d :: place a l

def sort : List Factor → List Factor
  | [] => []
  | a :: l => place a (sort l)

theorem placed (a : Factor) (l : List Factor) : (place a l).Perm (a::l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons d l ih =>
    rw [place]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons d ih).trans (List.Perm.swap a d l)

theorem perm (l : List Factor) : (sort l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih => exact (placed a _).trans (List.Perm.cons a ih)

def sorted (D : Axes) (x : ℕ) := sort (D.factors x)

def count (D : Axes) := 3^D.signs.length * 2^D.masks.length

variable {T : Graph} {b : Book} (M : Table T b) (σ : ℕ → ℕ)

noncomputable def value : Factor → ℝ
  | .bin i j => M.x (σ i) .bin j
  | .tri i j => M.x (σ i) .tri j

noncomputable def weight (D : Axes) (x : ℕ) :=
  ((D.factors x).map (value M σ)).prod

lemma positive (D : Axes) (x : ℕ) : 0 < weight M σ D x := by
  unfold weight
  apply List.prod_pos
  intro y hy
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hy
  cases a <;> exact M.pos _ _ _

lemma agree {D : Axes} {x y : ℕ} (e : D.sorted x = D.sorted y) :
    weight M σ D x = weight M σ D y := by
  have h (z : ℕ) : (D.sorted z).Perm (D.factors z) := perm _
  exact ((((h x).symm.trans (e.symm ▸ h y)).map (value M σ))).prod_eq

private def Realized (D : Axes) :=
  ∃ G : Graph, ∃ f : ℕ → G.val.Letter, M.V.val G = 1 ∧
    (∀ x, (G.val.mass (f x) : ℝ) = weight M σ D x) ∧
    ∀ x y z, x < D.count → y < D.count → z < D.count →
      G.val.H (f x) (f y) (f z) → Reads D.signs.length x y z

private theorem extend {D E : Axes} (g : Kind) (i : ℕ)
    (pick : ℕ → g.Index) (d : ℕ) (hd : 0 < d) (sz : E.count = D.count*d)
    (wt : ∀ x, weight M σ E x = M.x (σ i) g (pick x) * weight M σ D (x/d))
    (rel : ∀ x y z, g.model.H (pick x) (pick y) (pick z) →
      Reads D.signs.length (x/d) (y/d) (z/d) → Reads E.signs.length x y z)
    (old : Realized M σ D) : Realized M σ E := by
  obtain ⟨G,f,hG,w,h⟩ := old
  have hx : ∃ j, 0 < M.x (σ i) g j := ⟨0,M.pos _ _ _⟩
  let U := g.model.graph (M.x (σ i) g) hx
  have hU : M.V.val U = 1 := (g.model.eq M.V hx).symm.trans (M.law _ _).unit
  refine ⟨Signed.product U G,fun x => (pick x,f (x/d)),?_,?_,?_⟩
  · rw [M.V.multiply U G _ rfl,hU,hG,one_mul]
  · intro x
    change (((M.x (σ i) g (pick x)).toNNReal * G.val.mass (f (x/d)) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul,Real.coe_toNNReal _ (M.pos _ _ _).le,w,wt]
  · intro x y z ax ay az r
    rw [sz] at ax ay az
    exact rel x y z r.1 (h _ _ _ ((Nat.div_lt_iff_lt_mul hd).mpr ax)
      ((Nat.div_lt_iff_lt_mul hd).mpr ay) ((Nat.div_lt_iff_lt_mul hd).mpr az) r.2)

private theorem realized (D : Axes) : Realized M σ D := by
  obtain ⟨s,l⟩ := D
  induction s with
  | nil =>
    induction l with
    | nil =>
      refine ⟨Binary.atom 1 one_pos,fun _ => (),Binary.atom_price _ _ _,?_,?_⟩
      · intro x
        simp [Binary.atom,Weighted.atom,weight,factors,prepend,labels]
      · intro x y z hx hy hz _
        simp only [count,List.length_nil,pow_zero,mul_one,Nat.lt_one_iff] at hx hy hz
        subst x y z
        exact diag _ _
    | cons i l ih =>
      exact extend M σ (D := ⟨[],l⟩) .bin i bit 2 (by decide)
        (by simp [count,pow_succ]) (by intro x; simp [weight,factors,prepend,labels,value]) (fun _ _ _ => bits) ih
  | cons i s ih =>
    exact extend M σ (D := ⟨s,l⟩) .tri i trit 3 (by decide)
      (by simp [count,pow_succ]; ring) (by intro x; simp [weight,factors,prepend,value]) (fun _ _ _ e h => ⟨e,h⟩) ih

theorem bound (D : Axes) {l : List ℕ} {a : ℝ}
    (h : Has M.V ⟨Reads D.signs.length,weight M σ D⟩ (fun x => x ∈ l) a)
    (sub : ∀ x ∈ l, x < D.count) : a ≤ 1 := by
  obtain ⟨G,f,eq,wt,rel⟩ := realized M σ D
  exact (h.bound G f (fun x y z hx hy hz => rel _ _ _ (sub x hx) (sub y hy) (sub z hz))
    (fun _ _ => wt _)).trans_eq eq

end Axes
end Shannon.Complete.Profiles
