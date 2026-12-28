module

public import Shannon.FlowerLetters

@[expose] public section

/-!
# The small physical comparisons

`G` and `W` price the odd and the nonempty even subsets on four
ordinary sites. `B` is the analogous even block of sizes two and
four on five sites. The `thin` and `late` comparisons pay for two
binary tags, keeping a third tag normalized at `(u,z)`.
-/

noncomputable section
namespace Shannon.Flower.Wide
open Tensor Target

variable {T : Graph} (V : Global T)

def oddTag (a b c : ℝ) :=
  let d := S V 2 1
  let t := 1 + S V 1 3
  A V (a*t) (S V (c*d) (b*t+a*d)) (S V (S V (2*b) c) (c + S V b (3*c)))

def bridge (t w u : ℝ) :=
  let d := S V (t*w*(1+u)) (w+1+t*u)
  S V d (t + u*S V w 1)

def thin (t w u z : ℝ) :=
  let r := S V (S V (t*w) t) w
  S V (4*r) (S V (S V (bridge V t w u) (1+z*r)) z)

def cornerTag (t w a b c d : ℝ) :=
  let r := S V (t*w*b+t*c) (t*b+w*a*S V t 1)
  S V (w*d*S V t 1) (S V r (t*a+w*b))

def late (t w u z a b c d : ℝ) :=
  let r := cornerTag V t w a b c d
  let p := S V (4*r) (S V (bridge V t w u) (u+z*r))
  S V (S V (S V (S V p 1) (1+z)) (1+z)) 1

def high (P Q v : ℝ) := S V (v*P) (v+Q)

/-- At each new ordinary site the singleton can join the other branch
as an independent summand. -/
def low (B W G v : ℝ) :=
  let y₂ := S V v 2
  let y₃ := S V (K V v v 1) (1+y₂)
  let y₄ := S V (S V (v*S V 1 3) (S V 2 1)) (1+y₃)
  let y₅ := S V (S V (v*G) W) (1+y₄)
  S V (S V (5*(v*A V 1 1 1)) B) (1+y₅)

/-- The common prices of all the restrictions, in the same valuation. -/
structure Frame where
  P : ℝ
  Q : ℝ
  B : ℝ
  W : ℝ
  G : ℝ
  pP : 1 ≤ P
  pQ : 1 ≤ Q
  pB : 1 ≤ B
  pW : 1 ≤ W
  pG : 1 ≤ G
  uP : P ≤ 64
  uQ : Q ≤ 64
  uB : B ≤ 32
  uW : W ≤ 16
  uG : G ≤ 16
  hP : Schedule.shellCost V 6 1 10 ≤ P
  hQ : S V (5*A V 1 1 1) B ≤ Q
  hB : S V G W ≤ B
  prime : A V 1 P Q ≤ S V 1 1 ^ 6
  odd : ∀ a b c, 0 < a → 0 < b → 0 < c → A V a b c = 1 → oddTag V a b c ≤ G
  narrow : ∀ t w u z, 0 < t → 0 < w → 0 < u → 0 < z → S V u z = 1 →
    thin V t w u z ≤ W * S V t 1 * S V w 1
  wide : ∀ t w u z a b c d, 0 < t → 0 < w → 0 < u → 0 < z →
    0 < a → 0 < b → 0 < c → 0 < d → S V u z = 1 → Adm.K V a b c d = 1 →
    late V t w u z a b c d ≤ W * S V t 1 * S V w 1
  tile : ∀ v, 0 < v →
    A V 1 (high V P Q v) (low V B W G v) ≤ S V 1 1 ^ 6 * S V v 1
  crossed : ∀ v w, 0 < v → 0 < w →
    A V 1 (S V (w*high V P Q v) (w+low V B W G v))
      (S V (v*low V B W G w) (v+S V (w*P) Q)) ≤ S V 1 1 ^ 6 * S V v 1 * S V w 1

end Shannon.Flower.Wide
