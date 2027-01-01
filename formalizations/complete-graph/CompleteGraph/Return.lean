module

public import CompleteGraph.Weighted

@[expose] public section

/-!
# The thirteen-word return at four letters

The three independent groups occupy successive positions of the ordered
three-letter graph. The last coordinate of each word is binary. Using
the same valuation at both ends lets us cancel the auxiliary binary factor.
-/

noncomputable section
namespace Shannon.Complete
open Tensor Signed Target
open scoped NNReal

/-- An independent weighted alphabet. -/
def free (n : ℕ) (m : Fin n → ℝ≥0) (h : ∃ i, 0 < m i) : Graph :=
  ⟨⟨Fin n, fun x y z => x = y ∧ y = z, fun _ => ⟨rfl,rfl⟩, m⟩, h⟩

theorem free_price {T : Graph} (V : Global T) (n : ℕ) (m : Fin n → ℝ≥0)
    (h : ∃ i, 0 < m i) : V.val (free n m h) = ∑ i, (m i : ℝ) := by
  refine le_antisymm (V.bounds _).2 ?_
  have hw : IsCode (free n m h).val.H (fun i : Fin n => fun _ : Fin 1 => i) :=
    fun _ _ _ g => g 0
  simpa [free] using V.code_bound (free n m h) (by decide : 0 < 1) _ hw

namespace Thirteen
abbrev Group := (Fin 4 ⊕ Fin 6) ⊕ Fin 3
abbrev Cell := (Fin 4 × Fin 4) × Fin 2

def first : Fin 4 → Cell :=
  ![((0,1),0), ((1,0),0), ((1,2),0), ((3,1),0)]
def second : Fin 6 → Cell :=
  ![((0,3),1), ((1,1),0), ((2,0),1), ((2,2),1), ((2,3),0), ((3,3),1)]
def third : Fin 3 → Cell :=
  ![((1,3),0), ((2,1),0), ((2,3),1)]

def word : Group → Cell := Sum.elim (Sum.elim first second) third

def weak (a b c : Cell) : Prop :=
  (K 4 a.1.1 b.1.1 c.1.1 ∧ K 4 a.1.2 b.1.2 c.1.2) ∧ S2 a.2 b.2 c.2

variable (x y : ℝ) (hx : 0 < x) (hy : 0 < y)

def mass (u : Cell) : ℝ≥0 := if u.2 = 0 then x.toNNReal else y.toNNReal

def A (hx : 0 < x) := free 4 (mass x y ∘ first)
  ⟨0,show 0 < x.toNNReal from Real.toNNReal_pos.mpr hx⟩
def B (hy : 0 < y) := free 6 (mass x y ∘ second)
  ⟨0,show 0 < y.toNNReal from Real.toNNReal_pos.mpr hy⟩
def C (hx : 0 < x) := free 3 (mass x y ∘ third)
  ⟨0,show 0 < x.toNNReal from Real.toNNReal_pos.mpr hx⟩

def source (hx : 0 < x) (hy : 0 < y) :=
  pair true (pair true (A x y hx) (B x y hy)) (C x y hx)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def reading (hx : 0 < x) (hy : 0 < y) :
    Weighted.Reading (source x y hx hy).val
      (product (product (graph 4) (graph 4)) (Binary.weighted x y hy)).val where
  word := word
  projects := by
    change ∀ a b c : Group, weak (word a) (word b) (word c) → _
    rintro ((a|a)|a) ((b|b)|b) ((c|c)|c) <;>
      simp only [source, pair, A, B, C, free, Weighted.pair] <;>
      try trivial
    all_goals revert a b c; unfold weak K S2; decide +kernel
  weights := by
    change ∀ a : Group, (1 * 1 : ℝ≥0) * mass x y (word a) = _
    rw [one_mul]
    rintro ((_|_)|_) <;> rw [one_mul] <;> rfl

variable {T : Graph} (V : Global T)
include hx hy

lemma prices :
    V.val (A x y hx) = 4*x ∧ V.val (B x y hy) = 2*x+4*y ∧ V.val (C x y hx) = 2*x+y := by
  simp [A,B,C, free_price, Fin.sum_univ_succ, Function.comp, first, second, third, mass,
    max_eq_left hx.le, max_eq_left hy.le]
  constructor
  · ring
  · constructor <;> ring

theorem return_bound :
    S V (S V (4*x) (2*x+4*y)) (2*x+y) ≤ V.val (graph 4)^2 * S V x y := by
  obtain ⟨ha,hb,hc⟩ := prices x y hx hy V
  have h := V.transport _ _ (reading x y hx hy)
  rw [V.multiply _ _ (product _ _) rfl, V.multiply _ _ (product _ _) rfl,
    ← sq, Binary.value V hy (g := Binary.weighted x y hy) rfl, ← ordered_value V _ _ hy] at h
  refine le_trans (s_pair V ((show 0 < 4*x by positivity).trans_le (s_left V _ _))
    (by positivity) ?_ hc.ge) h
  exact s_pair V (by positivity) (by positivity) ha.ge hb.ge

end Thirteen

end Shannon.Complete
