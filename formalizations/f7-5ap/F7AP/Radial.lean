module

public import F7AP.Forms
public import Mathlib.Tactic.FinCases

/-!
# A symmetric certificate for 33 marks

The allowed pairs of squared norms are (0, 0), (2, 0) and (0, 4).
The scores depend only on the two squared norms and the flag.
We anchor a reading at a high position. At that position at least
one plane vector is zero. Thus only one linear coefficient remains
to be tested in the two quadratic norms along the reading.
-/

@[expose] public section
namespace Shannon.Five

def marked (p : P) : Bool :=
  decide ((p.1 = 0 ∧ (p.2 = 0 ∨ p.2^2 = 4)) ∨ (p.2 = 0 ∧ p.1^2 = 2))

theorem mark_axis {u : U} (h : marked (Q u)) : u.1 = 0 ∨ u.2 = 0 := by
  rcases of_decide_eq_true h with h|h
  · exact Or.inl (q_zero _ h.1)
  · exact Or.inr (q_zero _ h.1)

set_option maxRecDepth 4096 in
theorem count_marked : Fintype.card {u : U // marked (Q u)} = 33 := by decide +kernel

namespace Radial

def bin (a : K) := if a = 0 then 0 else if a^2 = 1 then 1 else if a^2 = 2 then 2 else 3

/-- The rows and columns of the table index squares in order 0, 1, 2, 4.
A triple (u, v, z) gives low scores (u, v) and high scores (u − 2z, v + z). -/
def prices : List (ℕ × ℕ × ℕ) :=
  [(1409,222,261), (980,479,0), (980,479,3), (979,481,0),
   (1478,6,0), (1039,375,0), (1085,240,0), (959,402,0),
   (1366,0,0), (1176,384,0), (1218,249,0), (880,472,0),
   (1413,114,80), (837,504,0), (946,413,0), (0,821,0)]

def price (p : P) (flag : Bool) : Score :=
  let (u,v,z) := prices[bin p.1 + 4 * bin p.2]?.getD (0,0,0)
  if flag then (u - 2 * z, v + z) else (u, v)

/-- The determinant constraint on the linear coefficient of one norm. -/
def fits (a b c : K) : Prop := ∃ z : K, z^2 = 4*a*c - b^2

instance (a b c : K) : Decidable (fits a b c) := by unfold fits; infer_instance

theorem possible (a d : P) : fits (q a) (bil a d) (q d) := by
  refine ⟨2 * (a.1*d.2 - a.2*d.1), ?_⟩
  unfold bil q
  ring

def direction (y : P) (s : K) : P := if y.1 = 0 then (0, s) else (s, 0)

def first (e : Row Bool) : Fin 5 :=
  if e 0 then 0 else if e 1 then 1 else if e 2 then 2 else if e 3 then 3 else 4

def curve (y v d : P) (j i : Fin 5) : P :=
  let t := slot i - slot j
  y + t • v + t^2 • d

def Test (e : Row Bool) : Prop :=
  e (first e) → ∀ d : P, q d + delta e = 0 →
    ∀ y : P, marked y → ∀ s : K, let v := direction y s
    fits y.1 v.1 d.1 → fits y.2 v.2 d.2 →
    let f := curve y v d (first e)
    (∀ i, e i → marked (f i)) →
    Scored (fun i => price (f i) (e i)) (d = 0)

set_option synthInstance.maxSize 2048 in
instance (e : Row Bool) : Decidable (Test e) := by dsimp only [Test]; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem verified : ∀ e : Row Bool, Test e := by decide +kernel

private theorem directed (a d : U) (h : marked (Q a)) :
    ∃ s, direction (Q a) s = pol a d := by
  by_cases hy : (Q a).1 = 0
  · refine ⟨(pol a d).2, ?_⟩
    simp [direction, hy, pol, q_zero a.1 hy, bil]
  · have he := (mark_axis h).resolve_left (fun e => hy (by simp [Q, e]))
    exact ⟨(pol a d).1, by simp [direction, hy, pol, he, bil]⟩

theorem scored {f : Row U} {d : U} (h : ∀ i, f i = f 0 + slot i • d) (e : Row Bool)
    (hm : ∀ i, e i → marked (Q (f i))) (he : q (Q d) + delta e = 0) :
    Scored (fun i => price (Q (f i)) (e i)) (Same f) := by
  have done (hd : d = 0) : Same f := fun i => by simpa [hd] using h i
  by_cases hh : e (first e)
  · let j := first e
    have hs := verified e hh (Q d) he (Q (f j)) (hm j hh)
    obtain ⟨s, hs'⟩ := directed (f j) d (hm j hh)
    specialize hs s
    dsimp only at hs
    rw [hs'] at hs
    have eq : curve (Q (f j)) (pol (f j) d) (Q d) j = fun i => Q (f i) := by
      funext i
      unfold curve
      dsimp only
      rw [← Q_line, sub_smul, h j, add_assoc, add_comm (slot j • d), sub_add_cancel, ← h i]
    rw [eq] at hs
    exact (hs (possible _ _) (possible _ _) hm).imp fun hz => done (Q_zero hz)
  · have low (i) : e i = false := by
      unfold first at hh
      fin_cases i <;> grind
    simp only [low]
    have hf := done (Q_zero (q_zero _ (by simpa [delta, bit, low] using he)))
    exact hf.scored (fun u => price (Q u) false) hf

end Radial
end Shannon.Five
