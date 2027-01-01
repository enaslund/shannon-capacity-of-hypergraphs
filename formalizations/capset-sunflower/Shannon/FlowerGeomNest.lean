module

public import Shannon.FlowerGeomCube

@[expose] public section

/-!
# A seven-position quotient with two nested comparisons

The two arms below the empty mask can be evaluated separately. The
first starts with a signed quotient. Part of the second has the same
four-letter relation as the six-site shell. Its last two roles may be
averaged by convexity, even at unequal weights on all seven positions.
-/

noncomputable section
namespace Shannon.Flower
open Tensor Target Cube Mask

variable {T : Graph} (V : Global T)

private lemma average {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    shellCost V a b ((c + d) / 2) ≤ shell.price V ![a, b, c, d] := by
  let u := ![a, b, c, d]
  let v := ![a, b, d, c]
  let swap : Fin 4 → Fin 4 := ![0, 1, 3, 2]
  have he : shell.price V v ≤ shell.price V u := by
    rw [shell.eq V (w := v) ⟨0, ha⟩, shell.eq V (w := u) ⟨0, ha⟩]
    apply V.transport _ _ ⟨swap, ?_, ?_⟩
    · change ∀ i j k, Cube.shellRel (swap i) (swap j) (swap k) → Cube.shellRel i j k
      unfold Cube.shellRel swap
      decide
    · intro i
      fin_cases i <;> rfl
  have hu : ∀ i, 0 ≤ u i := by intro i; fin_cases i <;> simp [u] <;> positivity
  have hv : ∀ i, 0 ≤ v i := by intro i; fin_cases i <;> simp [v] <;> positivity
  apply le_trans (shell.mix V hu hv (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) ?_)
  · change _ ≤ shell.price V u
    linarith only [he]
  · intro i
    fin_cases i <;> simp [u, v] <;> linarith

namespace Nest
open Mask.Tree (one add ord)
set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

def center := Tree.row [1, 2, 4, 8, 16, 32, 64]

def left := Tree.signed (one 100)
  (ord (.row [122, 110, 103, 117, 121]) (add (.row [82, 84, 76, 67, 73])
    (ord (one 63) (.row [26, 14, 7, 21, 25, 50, 52, 44, 35, 41]))))
  (ord (ord (ord (one 63) (one 47)) (one 55))
    (ord (ord (.row [59, 121]) (.row [25, 41, 122])) (.row [26, 82, 73, 50])))

def right := Tree.signed (.row [97, 98])
  (ord (.row [115, 118, 107, 109, 124]) (add (.row [49, 37, 38, 42, 56])
    (ord (one 95) (.row [19, 22, 11, 13, 28, 81, 69, 70, 74, 88]))))
  (ord (add (ord (one 95) (one 91)) (one 124)) (.row [28, 88, 56]))

def high := Tree.signed center left right

def other := ord
  (.signed (.row [5, 9, 17, 33, 65]) (.row [29, 57, 77, 101, 113]) (.row [45, 53, 85, 89, 105]))
  (ord (ord (ord (.row [108, 116]) (one 60)) (add (ord (one 92) (.row [12, 20, 68])) (one 36)))
    (ord (ord (ord (.row [104, 112]) (one 96)) (.row [24, 48, 72])) (.row [40, 80])))

def lowCenter : List ℕ := [3, 6, 10, 18, 34, 66]
def lowLeft : List ℕ := [15, 23, 43, 54, 58, 78, 83, 90, 99, 102]
def lowRight : List ℕ := [27, 30, 39, 46, 51, 71, 75, 86, 106, 114]

def low (w : ℕ → ℝ) :=
  shellCost V (lowCenter.map w).sum (w 127) (((lowLeft.map w).sum + (lowRight.map w).sum) / 2)

theorem nest (v : ℕ → ℝ) (hv : ∀ j, 0 < v j) :
    let w := digits v 0 7
    A V 1 (high.eval V w) (S V (low V w) (other.eval V w)) ≤ cost V v 0 7 := by
  intro w
  have hw (x) : 0 < w x :=
    Finset.prod_pos (fun j _ => by split <;> first | exact hv _ | exact one_pos)
  have a := row V hw (l := lowCenter) (by decide +kernel)
  have b := single V (hw 127)
  have c := row V hw (l := lowLeft) (by decide +kernel)
  have d := row V hw (l := lowRight) (by decide +kernel)
  have l := (a.shell b c d (by decide +kernel)).lower
    (show 0 < low V w by
      apply lt_of_lt_of_le _ (shell.lower V _ 0)
      exact a.pos) (average V a.pos b.pos c.pos d.pos)
  have r := l.ord (other.sound V hw (by decide +kernel)) (by decide +kernel)
  have h := high.sound V hw (by decide +kernel)
  have z := single V (hw 0)
  have zero : w 0 = 1 := by simp [w, digits]
  rw [zero] at z
  exact (z.signed h r (empty_center (by decide +kernel))).cube 7 v hv (by decide +kernel)
    (fun _ _ => rfl)

end Nest
end Shannon.Flower
