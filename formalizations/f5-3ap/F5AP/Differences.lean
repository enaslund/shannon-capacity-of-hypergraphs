module

public import F5AP.Layers

/-!
# Forward differences in two prices

A price built by addition and multiplication of nonnegative prices
admits a lower estimate at any smaller arguments. Use the two forward
differences at the upper corner to bound how much it can lose.
All calculations here are on integers.
-/

@[expose] public section
namespace Shannon.Five.Refined

/-- From the upper value b, one more unit gives c in one direction
or d in the other. The lower value a is i and j units away. -/
structure Estimate (i j a b c d : ℕ) : Prop where
  low : a ≤ b
  fst : b ≤ c
  snd : b ≤ d
  bound : b ≤ a + ((c-b)*i+(d-b)*j)

namespace Estimate

variable {i j a b c d x y z w : ℕ}

lemma add (u : Estimate i j a b c d) (v : Estimate i j x y z w) :
    Estimate i j (a+x) (b+y) (c+z) (d+w) := by
  refine ⟨Nat.add_le_add u.low v.low,Nat.add_le_add u.fst v.fst,Nat.add_le_add u.snd v.snd,?_⟩
  have p := u.fst
  have q := u.snd
  have r := v.fst
  have s := v.snd
  rw [show c+z-(b+y) = c-b+(z-y) by omega, show d+w-(b+y) = d-b+(w-y) by omega]
  convert Nat.add_le_add u.bound v.bound using 1
  ring

lemma product (h : b ≤ c) (k : y ≤ z) :
    b*(z-y)+(c-b)*y ≤ c*z-b*y := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le k
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  apply Nat.le_sub_of_add_le
  exact le_trans (Nat.le_add_right _ (i*j)) (le_of_eq (by ring))

lemma mul (u : Estimate i j a b c d) (v : Estimate i j x y z w) :
    Estimate i j (a*x) (b*y) (c*z) (d*w) := by
  refine ⟨Nat.mul_le_mul u.low v.low,Nat.mul_le_mul u.fst v.fst,Nat.mul_le_mul u.snd v.snd,?_⟩
  calc
    b*y ≤ (a+((c-b)*i+(d-b)*j))*y := Nat.mul_le_mul_right _ u.bound
    _ ≤ a*x+((b*(z-y)+(c-b)*y)*i+(b*(w-y)+(d-b)*y)*j) := by
      have h := Nat.mul_le_mul_left a v.bound
      rw [mul_add a x] at h
      have g := Nat.mul_le_mul_right ((z-y)*i+(w-y)*j) u.low
      linarith only [h,g]
    _ ≤ _ := Nat.add_le_add_left (Nat.add_le_add
      (Nat.mul_le_mul_right i (product u.fst v.fst))
      (Nat.mul_le_mul_right j (product u.snd v.snd))) _

end Estimate

def Rises (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ ⦃x y p u⦄, x ≤ p → y ≤ u →
    Estimate (p-x) (u-y) (f x y) (f p u) (f (p+1) u) (f p (u+1))

namespace Rises

variable {f g : ℕ → ℕ → ℕ}

lemma const (k : ℕ) : Rises (fun _ _ => k) := by
  intro x y p u _ _
  exact ⟨le_rfl,le_rfl,le_rfl,Nat.le_add_right _ _⟩

lemma fst : Rises (fun p _ => p) := by
  intro x y p u h _
  dsimp only
  refine ⟨h,by omega,le_rfl,?_⟩
  simp [Nat.add_sub_cancel' h]

lemma snd : Rises (fun _ u => u) := by
  intro x y p u _ h
  dsimp only
  refine ⟨h,le_rfl,by omega,?_⟩
  simp [Nat.add_sub_cancel' h]

lemma sub (k : ℕ) : Rises (fun p _ => p-k) := by
  intro x y p u h _
  dsimp only
  refine ⟨by omega,by omega,le_rfl,?_⟩
  by_cases hp : k ≤ p
  · rw [show p+1-k-(p-k) = 1 by omega,one_mul]
    omega
  · omega

lemma add (h : Rises f) (k : Rises g) : Rises (fun p u => f p u+g p u) :=
  fun _ _ _ _ a b => (h a b).add (k a b)

lemma mul (h : Rises f) (k : Rises g) : Rises (fun p u => f p u*g p u) :=
  fun _ _ _ _ a b => (h a b).mul (k a b)

lemma mono {x y p u} (h : Rises f) (a : x ≤ p) (b : y ≤ u) : f x y ≤ f p u :=
  (h a b).low

end Rises
end Shannon.Five.Refined

/-!
## Applying the forward difference estimate to the two passes

First show that both counts (before and after the cutoff) satisfy
the estimate. This works for any choice of the transfers.
-/

namespace Shannon.Five.Refined

structure Counted (f : ℕ → ℕ → Count) : Prop where
  low : Rises (fun p u => (f p u).low)
  high : Rises (fun p u => (f p u).high)

namespace Counted

variable {f g : ℕ → ℕ → Count} {x y : ℕ → ℕ → ℕ}

lemma fixed (c) : Counted (fun _ _ => c) := ⟨.const _,.const _⟩

lemma one (i : Bool) (a : Rises x) : Counted (fun p u => Count.one i (x p u)) := by
  cases i
  · exact ⟨a,.const 0⟩
  · exact ⟨.const 0,a⟩

lemma join (h : Counted f) (e : Counted g) :
    Counted (fun p u => (f p u).join (g p u)) :=
  ⟨h.low.add e.low,h.high.add e.high⟩

lemma mul (h : Counted f) (a : Rises x) :
    Counted (fun p u => (f p u).mul (x p u)) :=
  ⟨a.mul h.low,a.mul h.high⟩

lemma bill (h : Counted f) (a : Rises x) (b : Rises y) :
    Rises (fun p u => (f p u).bill (x p u) (y p u)) :=
  (h.low.mul a).add (h.high.mul b)

lemma enter (h : Counted f) (i : Bool) (k : ℕ) (a : Rises x) (b : Rises y) :
    Counted (fun p u => (f p u).enter i (36*k) (2*k) (x p u) (y p u)) :=
  (one i ((Rises.const (2*k)).mul a)).join
    ((h.mul (.const (36*k))).join (one i ((Rises.const (2*k)).mul b)))

end Counted

structure TotalRise (f : ℕ → ℕ → Totals) : Prop where
  terms : Counted (fun p u => (f p u).terms)
  early : ∀ m, Rises (fun p u => (f p u).early m)
  late : ∀ m, Rises (fun p u => (f p u).late m)

namespace TotalRise

variable (k : ℕ) {f : ℕ → ℕ → Totals}

local macro "rise" : tactic => `(tactic|
  repeat' first | exact Rises.const _ | exact Rises.fst | exact Rises.snd
                | apply Rises.add | apply Rises.mul)

lemma initial : TotalRise (Totals.init k) := by
  refine ⟨.fixed (.one true (138*k*k)),?_,?_⟩ <;> intro m <;> cases m <;> rise

lemma enter (h : TotalRise f) (i : Bool) :
    Counted (fun p u => (f p u).enter k i) :=
  h.terms.enter i k (h.early .normal) (h.late .normal)

lemma extend (h : TotalRise f) :
    TotalRise (fun p u => (f p u).extend k p u) := by
  have m : Rises (priceW k) := by rise
  exact ⟨h.enter k true,fun i => (Rises.const (29*k)).mul (h.early i),
    fun i => m.mul (h.late i)⟩

lemma close (h : TotalRise f) (i j l : Bool) (a b : Move) :
    Counted (fun p u => (f p u).close k p i j l a b) := by
  have x : Rises (fun p _ => 23*k+2*p) := by rise
  have y : Rises (fun p _ => 21*k+3*p) := by rise
  have z : Rises (fun p _ => 21*k+2*p) := by rise
  have d := Rises.const (29*k)
  exact ((h.enter k l).enter j k (d.mul (h.early b)) (x.mul (h.late b))).enter i k
    (d.mul (d.mul (h.early a))) (y.mul (z.mul (h.late a)))

lemma one : Counted (short1 k) :=
  (initial k).terms.enter true k ((initial k).early .single) ((initial k).late .single)

lemma two : Counted (short2 k) := by
  have a : Rises (fun p _ => 21*k+3*p) := by rise
  exact ((initial k).enter k true).enter true k
    ((Rises.const (29*k)).mul ((initial k).early .more)) (a.mul ((initial k).late .more))

end TotalRise
end Shannon.Five.Refined

/-!
## Price estimates for the rows

The ordinary count and the carry count do not depend on either price.
In particular the subtraction in the count of single marks takes
place entirely between constants.
-/

namespace Shannon.Five.Refined

def Fixed (f : ℕ → ℕ → ℕ) := ∀ p u, f p u = f 0 0

lemma Fixed.rises {f} (h : Fixed f) : Rises f := by
  rw [show f = fun _ _ => f 0 0 by funext p u; exact h p u]
  exact .const _

structure BillRise (f : ℕ → ℕ → Bill) : Prop where
  ways : Counted (fun p u => (f p u).ways)
  double : Counted (fun p u => (f p u).row.double)
  plain : Rises (fun p u => (f p u).row.plain)
  single : Rises (fun p u => (f p u).row.single)
  saved : Rises (fun p u => (f p u).row.saved)
  ordinary : Fixed (fun p u => (f p u).row.ordinary)
  carry : Fixed (fun p u => (f p u).row.carry)

namespace BillRise

variable (k : ℕ) {f : ℕ → ℕ → Bill}

local macro "rise" : tactic => `(tactic|
  repeat' first | exact Rises.const _ | exact Rises.fst | exact Rises.snd
                | apply Rises.add | apply Rises.mul)

lemma last : BillRise (Bill.last k) :=
  ⟨(TotalRise.initial k).terms,.fixed (twoSize k).double,.const (twoSize k).plain,
    .const (twoSize k).single,.const (twoSize k).saved,fun _ _ => rfl,fun _ _ => rfl⟩

lemma add {w : ℕ → ℕ → Count} (h : BillRise f) (q : Counted w) :
    BillRise (fun p u => (f p u).add k p u (w p u)) := by
  have r := Rises.const (36*k)
  have m := Rises.const (2*k)
  have a : Rises (priceH k) := by rise
  have z : Fixed (fun p u => 2*k*(f p u).row.ordinary-2*k*(f p u).row.carry) := by
    intro p u
    dsimp only
    exact congrArg₂ (fun x y => 2*k*x-2*k*y) (h.ordinary p u) (h.carry p u)
  exact ⟨q,(h.ways.mul m).join (h.double.mul a),r.mul h.plain,
    z.rises.add (r.mul h.single),(m.mul h.carry.rises).add (r.mul h.saved),
    fun p u => congrArg (36*k*·) (h.ordinary p u),
    fun p u => congrArg (6*k*·) (h.carry p u)⟩

lemma four : BillRise (Bill.four k) := by
  have a := TotalRise.initial k
  have b := (((last k).add k (TotalRise.one k)).add k (TotalRise.two k)).add k
    (a.close k true true true .few .few)
  exact b.add k ((a.extend k).close k true true true .few .few)

lemma eleven : BillRise (Bill.eleven k) := by
  have a := ((TotalRise.initial k).extend k).extend k
  have b := (four k).add k (a.close k false true true .normal .more)
  have c := b.add k ((a.extend k).close k false false true .normal .normal)
  exact c.add k (((a.extend k).extend k).close k false false false .normal .normal)

lemma twelve : BillRise (Bill.twelve k) := by
  have a := ((TotalRise.initial k).extend k).extend k
  have b := (four k).add k (a.close k true true true .normal .more)
  have c := a.extend k
  have e := b.add k (c.close k false true true .normal .normal)
  have g := e.add k ((c.extend k).close k false false true .normal .normal)
  exact g.add k (((c.extend k).extend k).close k false false false .normal .normal)

lemma marks (h : BillRise f) : Rises (fun p u => (f p u).marks k p) := by
  have r := Rises.const (36*k)
  have a : Rises (fun p _ => (33*k+p)*(2*k)+2*k*(36*k)) := by rise
  exact ((h.single.mul r).mul r).add (a.mul h.ordinary.rises)

lemma left (h : BillRise f) (g : ℕ) : Rises (fun p u => (f p u).left k p g) := by
  have r := Rises.const (36*k)
  have a := (h.saved.mul ((Rises.const (33*k)).add .fst)).add (h.plain.mul (.const (15*k)))
  exact ((a.mul r).mul r).add ((h.marks k).mul (.const (29*k+g)))

lemma pairs (h : BillRise f) : Rises (fun p u => (f p u).pairs k p (priceH k p u)) := by
  have a : Rises (fun p u => fullPrice k p (priceH k p u)) := by rise
  have b : Rises (fun p u => specialPrice k p (priceH k p u)) := by rise
  have c : Rises (fun p _ => (19*k+p)*(2*k)) := by rise
  have d : Rises (fun p u => (19*k+p)*priceH k p u) := by rise
  have e : Rises (fun p u => (18*k+p)*priceH k p u+k*(36*k)) := by rise
  exact ((h.double.bill a b).add (((Rises.const (33*k)).add .fst).mul
    (h.ways.bill c c))).add ((Rises.const (2*k)).mul (h.ways.bill d e))

end BillRise
end Shannon.Five.Refined
