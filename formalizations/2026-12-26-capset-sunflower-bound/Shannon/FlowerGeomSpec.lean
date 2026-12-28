module

public import Shannon.SeedBound

@[expose] public section

/-!
# Six-site restrictions for the sunflower comparison

A mask lists the doubled positions. The empty mask serves as a center.
The first positive arm P uses sizes 1, 3 and 6, the second Q uses sizes
2 and 4. Inside Q, splitting on the first position leaves the pairs and
quadruples on five sites, with price B. The estimates of B use two or
three additional binary positions on the last four sites.

All comparisons hold in the same valuation, at arbitrary positive
weights on the additional positions.
-/

noncomputable section
namespace Shannon.Flower
open Tensor Target Schedule

variable {T : Graph} (V : Global T)

/-- Four singletons and their complements. -/
def G := S V (S V 2 1) (1 + S V 1 3)

/-- Price of the three nonempty subsets of two extra positions. -/
def tagPair (t w : ℝ) := S V (S V (t*w) t) w

def W2 (t w : ℝ) :=
  let r := tagPair V t w
  let p := S V (S V (2*t*w) (t+w+1)) (t+S V w 1)
  S V (S V (S V (4*r) p) 2) (S V 2 1)

/-- The third position is paid even where the entire factor is retained. -/
def W3 (t w v : ℝ) :=
  let r := tagPair V t w
  let f := S V v 1
  let d := S V (t*w*(f+v)) (w*f+f+t*v)
  let e := S V d (t*f+v*S V w 1)
  S V (4*r*f) (S V (S V e (f+r)) 1)

def X (P Q v : ℝ) := S V (v*P) (Q+v)

def Y (B v : ℝ) :=
  let r := 5*A V 1 1 1
  S V (S V (v*r) B) (1+S V (v*B) r)

/-- In the second arm we can keep another six-position shell. It omits
the singleton on the extra position, already used by the first arm. -/
def Yminus (B v : ℝ) :=
  let r := 5*A V 1 1 1
  S V (S V (v*r) B) (1+shellCost V 5 v (5*(1+v)))

structure Geometry where
  P : ℝ
  Q : ℝ
  B : ℝ
  pP : 1 ≤ P
  pQ : 1 ≤ Q
  pB : 1 ≤ B
  uP : P ≤ 64
  uQ : Q ≤ 64
  uB : B ≤ 32
  hP : shellCost V 6 1 10 ≤ P
  hQ : S V (5*A V 1 1 1) B ≤ Q
  w2 : ∀ t w, 0 < t → 0 < w →
    S V (G V) (W2 V t w / (S V t 1 * S V w 1)) ≤ B
  w3 : ∀ t w v, 0 < t → 0 < w → 0 < v →
    S V (G V) (W3 V t w v / (S V t 1 * S V w 1 * S V v 1)) ≤ B
  prime : A V 1 P Q ≤ S V 1 1 ^ 6
  shuffle : ∀ v, 0 < v → A V 1 (X V P Q v) (Y V B v) ≤ S V 1 1 ^ 6 * S V v 1
  cross : ∀ v w, 0 < v → 0 < w →
    A V 1 (S V (w * X V P Q v) (Y V B v + w))
      (S V (v * Y V B w) (S V (w * P) Q + v)) ≤ S V 1 1 ^ 6 * S V v 1 * S V w 1
  crane : ∀ v, 0 < v → A V 1 (X V P Q v) (Yminus V B v) ≤ S V 1 1 ^ 6 * S V v 1
  crane2 : ∀ v w, 0 < v → 0 < w →
    A V 1 (S V (w * X V P Q v) (Yminus V B v + w))
      (S V (v * Y V B w) (S V (w * P) Q + v)) ≤ S V 1 1 ^ 6 * S V v 1 * S V w 1

end Shannon.Flower
