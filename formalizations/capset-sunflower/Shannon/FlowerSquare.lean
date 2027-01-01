module

public import Shannon.FlowerGates

@[expose] public section

/-!
# A ternary square

Group a weighted square of the ternary line into the two diagonals
of its ordinary square, the four positions off the square, and the
exceptional corner. The first three groups project to a segment.
One such comparison pays for two copies of the ternary line. An odd
remaining copy can use a singleton. This keeps all payments integral.
-/

namespace Shannon.Flower.Wide
open Tensor Region Trees Target

namespace Square
variable {T : Graph} (V : Global T)

local instance lineRel (i j k) : Decidable (C3 i j k) := by unfold C3; infer_instance
local instance binaryRel (i j k) : Decidable (S2 i j k) := by unfold S2; infer_instance
local instance segmentRel (i j k) : Decidable (segment.H i j k) := by
  unfold segment Cube.segment
  infer_instance

private lemma groups {α : Type} {D : Host α} {R : Weak α} {l r s : List α} {a b c : ℝ}
    (pr : Projects D R id) (ok : Checks R segment.H ![l, r, s])
    (hl : Covers V D id l a) (hr : Covers V D id r b) (hs : Covers V D id s c) :
    Covers V D id (l ++ r ++ s) (segment.price V ![a, b, c]) := by
  refine Can.gate segment (P := fun i x => id x ∈ ![l, r, s] i) (w := ![a, b, c]) ?_ ?_ ?_
  · intro i
    fin_cases i <;> assumption
  · intro i x h
    fin_cases i <;> simp only [List.mem_append] at h ⊢ <;> tauto
  · exact fun i j k x y z hx hy hz h => ok _ _ _ _ hx _ hy _ hz (pr _ _ _ h)

theorem bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    segment.price V ![2 * a * b, a * a + b * b, 2 * c * (a + b)] ≤ K V a b c ^ 2 := by
  have n : Nonneg ![a, b, c] := by intro i; fin_cases i <;> assumption
  have h := Trees.Budget.model V ternary n
  let D := cross (ground ternary ![a, b, c]) (ground ternary ![a, b, c])
  have p : Projects D (together C3 C3) id := fun _ _ _ e => e
  have r (i j : Fin 3) : Covers V D id [(i, j)] (![a, b, c] i * ![a, b, c] j) :=
    Can.point (x := (i, j)) (List.mem_singleton_self _) (mul_nonneg (n i) (n j)) rfl
  have e := plus_cover p (by decide +kernel) (r 0 1) (r 1 0)
  have f := plus_cover p (by decide +kernel) (r 0 0) (r 1 1)
  have g := plus_cover p (by decide +kernel) (r 0 2) (r 1 2)
  have l := plus_cover p (by decide +kernel) (r 2 0) (r 2 1)
  have z := (h.pair h).bound (groups V p (by decide +kernel) e f
    (plus_cover p (by decide +kernel) g l))
  rw [pow_two, show 2 * a * b = a * b + b * a by ring,
    show 2 * c * (a + b) = a * c + b * c + (c * a + c * b) by ring]
  exact z

end Square

open Shannon.Flower.Stream

def Quote.twice : Quote → Quote → Quote
  | .amount f, .amount g =>
    .amount ⟨Nat.sqrt (f.value * scale), fun n => (f.pay (n / 2)).add (g.pay (n % 2))⟩
  | _, _ => .idle

lemma Quote.Valid.twice {x : Wallet} {q r : Quote} {u : ℝ}
    (h : Valid x q (u ^ 2)) (e : Valid x r u) : Valid x (q.twice r) u := by
  have hp := e.nonneg
  cases q <;> cases r
  · exact hp
  · exact hp
  · exact hp
  rw [Valid] at h e
  refine ⟨e.1, ?_⟩
  intro n
  apply Bill.Sound.mono ((h.2 (n / 2)).add (e.2 (n % 2)))
  have j : (↑(n / 2 : ℕ) : ℝ) * 2 + ↑(n % 2) = n :=
    by exact_mod_cast (by omega : n / 2 * 2 + n % 2 = n)
  rw [Real.log_pow, Nat.cast_ofNat, ← mul_assoc, ← add_mul, j]

def Book.triangle (b : Book) (k : ℕ) (a c d : Quote) :=
  (b.form .line k ![2 * a * c, a * a + c * c, 2 * d * (a + c)]).twice a

theorem Panel.triangle {b : Book} (M : Panel b) (k : ℕ)
    {a c d : Quote} {x y z : ℝ} (h : M.L a x) (e : M.L c y) (f : M.L d z) :
    M.L (b.triangle k a c d) (K M.V x y z) := by
  refine Quote.Valid.twice (Quote.Valid.mono ?_
    (Square.bound M.V h.nonneg e.nonneg f.nonneg)) (h.mono (ternary.lower M.V ![x, y, z] 0))
  refine M.form .line k (u := ![2 * x * y, x * x + y * y, 2 * z * (x + y)]) ?_
  intro i
  change Fin 3 at i
  fin_cases i
  · exact (M.two.mul h).mul e
  · exact (h.mul h).add (e.mul e)
  · exact (M.two.mul f).mul (h.add e)

end Shannon.Flower.Wide
