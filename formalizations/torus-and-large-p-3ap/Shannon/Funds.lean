module

public import Shannon.ShortCheck

@[expose] public section

/-!
# Financing the two continuations

A paid slot uses at least one of the two subtrees. At scale s one
such payment suffices to supply the factor s. An empty slot has
unit price and receives no increase.
-/

namespace Shannon.Row
noncomputable section
open Set Alphabet Shannon.Tree

structure Rates where
  primary : ℝ → ℝ
  test : ℝ → ℝ
  joint : ℝ → ℝ
  rp : ∀ x, 0 ≤ primary x
  rt : ∀ x, 0 ≤ test x
  rj : ∀ x, 0 ≤ joint x
  cp : Continuous primary
  ct : Continuous test
  cj : Continuous joint

structure Funds [regime : Policy] (V : Prices) (H F : Family) (R : Rates) (a s : ℝ) : Prop where
  ha : a ∈ Ioc (0:ℝ) 1
  hs : 1 ≤ s
  hm : Monotone H
  fm : Monotone F
  aux : ∀ y, -0.5 < y → s*R.test y ≤ cash V H y
  pair : ∀ y, -0.5 < y → s*R.joint y ≤ testPrice V H true y
  base : ∀ x, -0.5 < x → a*(s*R.primary x) ≤ cash V F x

inductive Route
  | free | low | high
deriving DecidableEq, Inhabited

inductive Test
  | free | minus | plus | leg
deriving DecidableEq, Inhabited

structure Ticket where
  route : Route
  test : Test
  twin : Bool
deriving Inhabited

namespace Route

def use (I : Route) (C : Board) (p : Law) (r z : ℝ) (F : Family) (x : ℝ) (X : Tree) : Prop :=
  match I with
  | .free => True
  | .low => C.ordinary p r 0 z X ∈ room F x
  | .high => C.high p r z X ∈ room F x

def value (I : Route) (R : Rates) (x : ℝ) : ℝ :=
  match I with
  | .free => 1
  | _ => R.primary x

variable [regime : Policy] {V : Prices} {H F : Family} {R : Rates} {a s x : ℝ}

lemma offer (I : Route) (h : Funds V H F R a s) (C : Board) (p : Law) (r z)
    (hx : -0.5 < x) :
    Offer V (if I = free then 1 else a*(s*R.primary x)) (I.use C p r z F x) := by
  cases I
  · exact Offer.free fun _ => trivial
  · exact ((Offer.cash (h.base x hx)).pull (k := 1) (n := 0) (by decide)
      (p.shear (p.k*(r-2*0)+(p.Q r C.τ z-0*p.Δ)))).weaken
        fun X hu => by simpa [use,Board.ordinary] using hu
  exact (Offer.cash (h.base x hx)).pull (k := -2) (n := 1) (by decide)
      (p.shear (p.k*flip r+p.R r C.τ z))

end Route

namespace Test

def use (I : Test) (H : Family) (y j : ℝ) (A : Tree) : Prop :=
  match I with
  | .free => True
  | .minus => (-4 : ℤ) • A ∈ room H y
  | .plus => j=1 → (2:ℕ) • A ∈ room H y
  | .leg => -A ∈ room H y

def value (I : Test) (R : Rates) (twin : Bool) (y : ℝ) : ℝ :=
  if I = plus ∧ twin then R.joint y
  else (if twin then 2 else 1)*(if I = free then 1 else R.test y)

lemma nonneg (I : Test) (R : Rates) (twin y) : 0 ≤ I.value R twin y := by
  have := R.rt y
  have := R.rj y
  unfold value; split_ifs <;> positivity

def claim (I : Test) (R : Rates) (s : ℝ) (twin : Bool) (y : ℝ) :=
  if I = free then (if twin then 2 else 1) else s*I.value R twin y

lemma claim_nonneg (I : Test) (R : Rates) (twin y) {s} (hs : 1 ≤ s) :
    0 ≤ I.claim R s twin y := by
  unfold claim
  have := zero_le_one.trans hs
  have := I.nonneg R twin y
  split_ifs <;> positivity

variable [regime : Policy] {V : Prices} {H F : Family} {R : Rates} {a s y : ℝ}

lemma offer (I : Test) (h : Funds V H F R a s) (j) (hy : -0.5 < y) :
    Offer V (I.claim R s false y) (I.use H y j) := by
  have hb := Offer.cash (h.aux y hy)
  cases I
  · exact Offer.free fun _ => trivial
  · simp only [claim,value,Bool.false_eq_true,and_false,reduceCtorEq,
      ite_false,one_mul]
    exact (hb.pull (k := -4) (n := 2) (by decide) 0).weaken fun _ hu => by simpa [use] using hu
  · simp only [claim,value,Bool.false_eq_true,and_false,reduceCtorEq,ite_false,one_mul]
    exact (hb.pull (k := 2) (n := 1) (by decide) 0).weaken fun _ hu _ => by
      simpa [two_zsmul,two_smul] using hu
  simp only [claim,value,Bool.false_eq_true,and_false,reduceCtorEq,ite_false,one_mul]
  exact (hb.pull (k := -1) (n := 0) (by decide) 0).weaken fun _ hu => by simpa [use] using hu

lemma pair (I : Test) (h : Funds V H F R a s) (hy : -0.5 < y) :
    TwoOffers V (I.claim R s true y) (I.use H y 0) (I.use H y 1) := by
  by_cases hp : I = plus
  · subst I
    have ht : TwoOffers V (s*R.joint y) (fun _ => True) (· ∈ room H y) :=
      ⟨_,_,isOpen_univ,room_open _ _,h.pair y hy,fun _ _ => trivial,fun _ a => a⟩
    exact (ht.pull (k := 2) (n := 1) (by decide) 0).weaken
      (fun _ _ h => (zero_ne_one h).elim) fun _ hu _ => by simpa [two_zsmul,two_smul] using hu
  have ht := (I.offer h 0 hy).two
  rw [show I.claim R s true y = 2*I.claim R s false y by
    by_cases he : I = .free <;> simp [claim,value,hp,he]; ring]
  exact ht.weaken (fun _ hu => hu) fun _ hu => by cases I <;> first | exact hu | contradiction

end Test

namespace Ticket
variable (K : Ticket) (R : Rates)

def price (x y) := K.test.value R K.twin y*K.route.value R x

def forgone : ℝ :=
  if K.route = .free ∧ K.test = .free then (if K.twin then 2 else 1) else 0

@[fun_prop] lemma cont {X : Type} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => K.price R (f x) (g x)) := by
  have h₁ : Continuous R.primary := R.cp
  have h₂ : Continuous R.test := R.ct
  have h₃ : Continuous R.joint := R.cj
  unfold price Test.value
  cases hk : K.route <;> simp only [Route.value] <;> split_ifs <;> fun_prop

lemma budget {a s} (ha : a ∈ Ioc (0:ℝ) 1) (hs : 1 ≤ s) (x y : ℝ) :
    a*(s*K.price R x y - (s-1)*K.forgone) ≤
      K.test.claim R s K.twin y * (if K.route = .free then 1 else a*(s*R.primary x)) := by
  have ht := K.test.nonneg R K.twin y
  have hp := zero_le_one.trans hs
  have h₁ := R.rp x
  rw [price,forgone,Test.claim]
  by_cases e : K.test = .free
  · simp only [e,ite_true, and_true]
    by_cases f : K.route = .free
    · simp [f,Route.value,Test.value]
      split <;> linarith [ha.2]
    rw [ite_eq_right f,show K.route.value R x = R.primary x by
      cases hh : K.route <;> first | rfl | contradiction]
    simp [Test.value,f]; split <;> exact le_of_eq (by ring)
  rw [ite_eq_right (by simp [e]),ite_eq_right e, mul_zero,sub_zero]
  by_cases f : K.route = .free
  · simp only [f,ite_true,Route.value,mul_one]
    exact mul_le_of_le_one_left (mul_nonneg hp ht) ha.2
  rw [ite_eq_right f,show K.route.value R x = R.primary x by
      cases hh : K.route <;> first | rfl | contradiction]
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hs) ha.1.le)
    (mul_nonneg (mul_nonneg hp ht) h₁)]

end Ticket
end
end Shannon.Row
