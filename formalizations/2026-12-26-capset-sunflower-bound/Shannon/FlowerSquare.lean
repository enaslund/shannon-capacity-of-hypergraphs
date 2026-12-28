module

public import Shannon.FlowerGates

@[expose] public section

/-!
# A ternary square

Group a weighted square of the ternary line into the two diagonals
of its ordinary square, the four positions off the square, and the
exceptional corner. The first three groups project to a segment.
The square root then gives a price for a single ternary line.
-/

namespace Shannon.Flower.Wide
open Tensor Region Adm.Partition Target

namespace Square
variable {T : Graph} (V : Global T)

local instance lineRel (i j k) : Decidable (C3 i j k) := by unfold C3; infer_instance
local instance binaryRel (i j k) : Decidable (S2 i j k) := by unfold S2; infer_instance
local instance segmentRel (i j k) : Decidable (segment.H i j k) := by
  unfold segment Seeds.segment
  infer_instance

private lemma groups {α : Type} {D : Host α} {R : Weak α} {l r s : List α} {a b c : ℝ}
    (pr : Projects D R id) (ok : Checks R segment.H ![l,r,s])
    (hl : Covers V D id l a) (hr : Covers V D id r b) (hs : Covers V D id s c) :
    Covers V D id (l ++ r ++ s) (segment.price V ![a,b,c]) := by
  refine Can.gate segment (P := fun i x => id x ∈ ![l,r,s] i) (w := ![a,b,c]) ?_ ?_ ?_
  · intro i
    fin_cases i <;> assumption
  · intro i x h
    fin_cases i <;> simp only [List.mem_append] at h ⊢ <;> tauto
  · exact fun i j k x y z hx hy hz h => ok _ _ _ _ hx _ hy _ hz (pr _ _ _ h)

theorem bound {v : ℝ} (hv : 0 < v) :
    S V (2*segment.price V ![v*v,v*v,2*v]) 1 ≤ K V v v 1 ^ 2 := by
  have n : Nonneg ![v,v,1] := by intro i; fin_cases i <;> simp <;> positivity
  have h := AdmVal.Budget.model V ternary n
  let D := cross (ground ternary ![v,v,1]) (ground ternary ![v,v,1])
  have p : Projects D (together C3 C3) id := fun _ _ _ e => e
  have r (i j : Fin 3) : Covers V D id [(i,j)] (![v,v,1] i * ![v,v,1] j) :=
    Can.point (x := (i,j)) (List.mem_singleton_self _) (mul_nonneg (n i) (n j)) rfl
  have a := plus_cover p (by decide +kernel) (r 0 1) (r 1 0)
  have b := plus_cover p (by decide +kernel) (r 0 0) (r 1 1)
  have c := plus_cover p (by decide +kernel) (r 0 2) (r 1 2)
  have d := plus_cover p (by decide +kernel) (r 2 0) (r 2 1)
  have g := groups V p (by decide +kernel) a b (plus_cover p (by decide +kernel) c d)
  have f := (h.pair h).bound (sun_cover p (by decide +kernel) g (r 2 2))
  have e : (fun i => (2:ℝ) * ![v*v,v*v,2*v] i) =
      ![v*v+v*v,v*v+v*v,v*1+v*1+(1*v+1*v)] := by
    funext i
    fin_cases i <;> simp <;> ring
  rw [← segment.scale V _ (by norm_num : (0:ℝ) ≤ 2),e,pow_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,one_mul] at f ⊢
  exact f

end Square

def Book.ternaryLine (b : Book) (k l : ℕ) (v : Quote) :=
  (b.sun l (2 * b.form .line k ![v*v,v*v,2*v]) 1).root

theorem Panel.ternaryLine {b : Book} (M : Panel b) (k l : ℕ) {t : Quote} {v : ℝ}
    (h : M.L t v) (hv : 0 < v) : M.L (b.ternaryLine k l t) (K M.V v v 1) := by
  have e : M.L (b.form .line k ![t*t,t*t,2*t]) (segment.price M.V ![v*v,v*v,2*v]) := by
    refine M.form .line k (u := ![v*v,v*v,2*v]) ?_
    intro i
    change Fin 3 at i
    fin_cases i
    · exact h.mul h
    · exact h.mul h
    · exact M.two.mul h
  exact Quote.Valid.root M.bounded (M.sun l (M.two.mul e) M.one)
    (ternary.nonneg M.V _) (Square.bound M.V hv)

end Shannon.Flower.Wide
