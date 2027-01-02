module

public import Shannon.Offers

@[expose] public section

/-!
# Accounting for a column

The four tests for the attached group and the four tests for the
remaining digits are listed separately. A signed column uses the
remaining digits for its internal comparison. A shared column sends
the same comparison to the attached group.
-/

namespace Shannon.Row
noncomputable section
open Set MeasureTheory Alphabet Filter Topology Shannon.Tree

structure Board where
  shared : Bool
  τ : ℝ
  h : ℝ
  h₀ : ℝ
  l₀ : ℝ
  l₁ : ℝ
  u : ℝ
  d₀ : ℝ
  d₁ : ℝ
  m : ℝ

namespace Board

variable (C : Board) (p : Law) (r v w l : ℝ) (H F G : Family)

def W : Rule :=
  if C.shared then Law.shared C.l₀ C.u C.d₀ C.d₁ C.m
  else p.signed r C.τ C.l₀ C.l₁ C.u C.d₀ C.d₁ C.m

def M₀ (z : ℝ) := C.d₀+C.m*z
def M₁ (z : ℝ) := C.d₁+C.m*z
def M (z : ℝ) := -(C.d₀+C.d₁)-C.m*twice z

structure Fits : Prop where
  tau : C.τ ∈ Icc 0 (3*p.D)
  left : -1 < -1/4-p.E+C.τ/2
  rise : C.h ≤ height v C.τ
  span : height (p.C-w) C.τ ≤ C.h₀
  cap : C.h₀ < 2
  wide : w < 2
  short : v < 1
  shared : C.shared → C.l₁ = 0

structure Takes (j z : ℝ) : Prop where
  index : j=0 ∨ j=1
  range : z ∈ Ioo 0 2
  cap : j=1 → twice z < p.edge C.τ+12*p.D
  last : twice z < 2+2*C.τ-2*l
  lo : (if j=0 then C.l₀ else C.l₁) < z
  hi : twice z < C.u

structure Aux (j z : ℝ) (A : Tree) : Prop where
  minus : z ≤ C.τ → p.negTest (room H) r C.τ z A
  plus : j=1 → p.edge C.τ ≤ twice z → p.posTest (room H) r C.τ z A
  left : C.shared → j=0 → z+C.l₁ ≤ C.u → -A ∈ room H (C.M₀ z)
  right : C.shared → j=1 → z+C.l₀ ≤ C.u → -A ∈ room H (C.M₁ z)
  mid : C.shared → C.l₀+C.l₁ ≤ twice z → (2:ℕ) • A ∈ room H (C.M z)

def ordinary (j z : ℝ) (X : Tree) :=
  X+p.shear (p.k*(r-2*j)+(p.Q r C.τ z-j*p.Δ))

def high (z : ℝ) (X : Tree) :=
  (-2:ℤ) • X+p.shear (p.k*flip r+p.R r C.τ z)

structure Tail (j z : ℝ) (X : Tree) : Prop where
  lo : j=0 → z ≤ C.h₀ → C.ordinary p r 0 z X ∈ room F (p.Q r C.τ z)
  hi : C.h ≤ z → C.high p r z X ∈ room F (p.R r C.τ z)
  left : C.shared = false → j=0 → z+C.l₁ ≤ C.u → C.ordinary p r 0 z X ∈ room G (C.M₀ z)
  right : C.shared = false → j=1 → z+C.l₀ ≤ C.u → C.ordinary p r 1 z X ∈ room G (C.M₁ z)
  mid : C.shared = false → C.l₀+C.l₁ ≤ twice z → C.high p r z X ∈ room G (C.M z)

def tests (j z : ℝ) :=
  p.scope (C.W p r) H F (if C.shared then H else G) r C.τ v w l j z

variable {C p H F G r v w l} {j z : ℝ} {A X : Tree}

set_option maxHeartbeats 750000 in
lemma member (b : C.Fits p v w) (t : C.Takes p l j z)
    (a : C.Aux p r H j z A) (x : C.Tail p r F G j z X) :
    (A,X) ∈ C.tests p r v w l H F G j z := by
  let U := put (angle (p.origin r C.τ+z/2+j)) A X
  have h : p.Tight H F r C.τ C.h C.h₀ j z U := by
    refine ⟨p.shows_at _ _ _ _ (A,X),t.index,t.range,t.cap,a.minus,a.plus,?_,?_⟩
    · intro hj hz
      simpa [Law.resume_eq,U,ordinary] using x.lo hj hz
    · intro hz
      simpa [Law.resume_eq,U,high] using x.hi hz
  have hs : U ∈ p.screen H F r v w l := by
    refine ⟨h.middle b.tau b.rise b.short t.last,?_⟩
    simpa only [sub_sub_cancel] using h.endpt b.left b.span b.cap
      (show p.C-(p.C-w) < 2 by simpa using b.wide)
  refine Law.scope_mem (X := (A,X)) (W := C.W p r) ?_ t.index t.range ?_ hs
  · unfold W
    split
    · exact Law.shared_regular _ _ _ _ _
    exact Law.signed_regular _ _ _ _ _ _ _ _ _
  · change (C.W p r).Strict _ j z U
    cases hc : C.shared
    · simp only [W,hc,Bool.false_eq_true,ite_false]
      refine ⟨t.lo,t.hi,?_,?_,?_⟩
      · intro hj hz
        simpa [Law.signed,U,Law.resume_eq,ordinary,Rule.M₀,M₀] using x.left hc hj hz
      · intro hj hz
        simpa [Law.signed,U,Law.resume_eq,ordinary,Rule.M₁,M₁] using x.right hc hj hz
      · intro hz
        simpa [Law.signed,U,Law.resume_eq,high,Rule.M,M] using x.mid hc hz
    · have hl := b.shared hc
      simp only [W,hc,ite_true]
      exact ⟨by simpa [Rule.lower,Law.shared,hl] using t.lo,t.hi,
        fun hj hz => a.left hc hj (by simpa [Law.shared,hl] using hz),
        a.right hc,fun hz => a.mid hc (by simpa [Law.shared,hl] using hz)⟩

variable [regime : Policy] (V : Prices)

def stream (C : Board) (p : Law) (r v w l : ℝ) (H F G : Family) :=
  Law.account V p (C.W p r) H F (if C.shared then H else G) r C.τ v w l

lemma total (hh : Safe H) (hg : Safe G) :
    (C.stream V p r v w l H F G).pay 0 2 ≤
      4*V.val full*quote V (p.screen H F r v w l) :=
  Law.account_pay V (by split <;> assumption)

def value (C : Board) (p : Law) (r v w l : ℝ) (H F G : Family) (j z : ℝ) :=
  pair.gain V (C.tests p r v w l H F G j z)

lemma value_nonneg : 0 ≤ C.value V p r v w l H F G j z :=
  (pair.bounds V (Law.scope_open _)).1

lemma alone {a b : ℝ} (d : C.Fits p v w) (t : C.Takes p l j z) (ha : 0 ≤ a)
    (u : Offer V a (C.Aux p r H j z)) (i : Offer V b (C.Tail p r F G j z)) :
    a*b ≤ C.value V p r v w l H F G j z :=
  Offer.pay (Law.scope_open _) ha u i (fun _ _ => member d t)

lemma separate (e : regime.split) :
    C.stream V p r v w l H F G z =
      C.value V p r v w l H F G 0 z + C.value V p r v w l H F G 1 z := by
  unfold stream
  rw [Law.account_eq,Budget.paired,ite_eq_left e]
  rfl

lemma one (hj : j=0 ∨ j=1) :
    C.value V p r v w l H F G j z ≤ C.stream V p r v w l H F G z := by
  unfold stream
  rw [Law.account_eq]
  rcases hj with rfl|rfl
  · exact pair.paired_one V (Law.scope_open _) (Law.scope_open _)
      (Law.scope_open _) (.inl Subset.rfl)
  exact pair.paired_one V (Law.scope_open _) (Law.scope_open _)
    (Law.scope_open _) (.inr Subset.rfl)

lemma together {a b : ℝ} (d : C.Fits p v w) (t : C.Takes p l 0 z)
    (s : C.Takes p l 1 z) (ha : 0 ≤ a)
    (u : TwoOffers V a (C.Aux p r H 0 z) (C.Aux p r H 1 z))
    (i : Offer V b (fun X => C.Tail p r F G 0 z X ∧ C.Tail p r F G 1 z X)) :
    a*b ≤ C.stream V p r v w l H F G z := by
  unfold stream
  rw [Law.account_eq]
  exact TwoOffers.pay (Law.scope_open _) (Law.scope_open _) ha u i
    (fun _ _ a b => member d t a b.1) (fun _ _ a b => member d s a b.2)

end Board
end
end Shannon.Row
