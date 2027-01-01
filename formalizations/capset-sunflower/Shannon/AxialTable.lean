module

public import Shannon.AxialStep
public import Shannon.AxialWords
public import Shannon.FiniteTree

@[expose] public section

/-!
# Labelled supports on six trits and one ordered bit

Each label selects a list of words having the same ordered bit.
The zero seventh trit lets us apply the usual pair completion test.
A table of incidences suffices for the geometric argument. To price
the leaves we also check that each list is a code without repetitions.
-/

noncomputable section
namespace Shannon.Axial.Base
open Tensor Target FiniteTree
open scoped NNReal
open Ternary (digit)
open Words (bit testBit)

abbrev Site := ℕ × Ternary.Word
abbrev Letter := Fin 2 × (Fin 6 → Trit)

def graph (v : ℝ) := Signed.product (Binary.sun v) (Seven.power 6)

def point (w : Ternary.Word) (i : Fin 6) : Trit := digit w i.castSucc
def read (s : Site) : Letter := (bit s.1, point s.2)

structure Layout where
  rows : List (ℕ × List Ternary.Word)
  test : ℕ → ℕ → ℕ → Bool
  valid : rows.all (fun r => r.2.all Ternary.valid) = true
  pad : ∀ r ∈ rows, ∀ x ∈ r.2, digit x 6 = 0
  pairs : rows.all (fun u => rows.all (WordCheck.compareRows rows (testBit test) u)) = true

namespace Layout
variable (D : Layout)

def Listed (l : ℕ) (x : Ternary.Word) : Prop := ∃ xs, (l, xs) ∈ D.rows ∧ x ∈ xs

def slice (l : List ℕ) (x : Letter) :=
  ∃ i ∈ l, ∃ w, D.Listed i w ∧ x = (bit i, point w)

lemma checked {i j k : ℕ} {x y z : Ternary.Word}
    (hx : D.Listed i x) (hy : D.Listed j y) (hz : D.Listed k z)
    (hb : S2 (bit i) (bit j) (bit k)) (h : ∀ t, C3 (point x t) (point y t) (point z t)) :
    D.test i j k = true ∨ (i = j ∧ j = k ∧ x = y ∧ y = z) := by
  obtain ⟨xs, hi, hx⟩ := hx
  obtain ⟨ys, hj, hy⟩ := hy
  obtain ⟨zs, hk, hz⟩ := hz
  have ha := WordCheck.check D.valid D.pairs i j k xs ys zs hi hj hk
    x y z hx hy hz (by
      intro t
      refine Fin.lastCases ?_ h t
      simpa only [show Fin.last 6 = 6 from rfl, D.pad _ hi _ hx,
        D.pad _ hj _ hy, D.pad _ hk _ hz] using C3_diag (0 : Trit))
  change (bit i).val + (bit j).val + (bit k).val ≠ 2 at hb
  simpa [testBit, hb] using ha

end Layout

structure ArmTable extends Layout where
  distinct : ∀ r ∈ rows, r.2.Nodup
  proper : ∀ i, test i i i = false

namespace ArmTable
variable (D : ArmTable) {v : ℝ}

def tagged := D.rows.map fun r => (r.1, r.2.map (Prod.mk r.1))

lemma untag {i : ℕ} {l : List Site} {w : Site}
    (h : (i, l) ∈ D.tagged) (hw : w ∈ l) : w.1 = i ∧ D.Listed i w.2 := by
  obtain ⟨⟨j, xs⟩, hm, e⟩ := List.mem_map.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
  exact ⟨rfl, xs, hm, hx⟩

def frame (hv : 0 < v) : Frame Site where
  host := graph v
  letter := Base.read
  leaves := D.tagged
  cost i := if bit i = 0 then v else 1
  weight i l hl w hw := by
    change (((Binary.sun v).val.mass (bit w.1) * (1 : ℝ≥0) : ℝ≥0) : ℝ) = _
    rw [(D.untag hl hw).1, mul_one]
    simp only [Binary.sun, Weighted.sun]
    split_ifs <;> simp [Real.coe_toNNReal _ hv.le]
  pos := by intros; split <;> positivity
  distinct r hr := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact (D.distinct s hs).map (fun x y h => congrArg Prod.snd h)
  crossing := D.test
  proper := D.proper
  check i j k xs ys zs hi hj hk x y z hx hy hz h := by
    obtain ⟨rfl, hx'⟩ := D.untag hi hx
    obtain ⟨rfl, hy'⟩ := D.untag hj hy
    obtain ⟨rfl, hz'⟩ := D.untag hk hz
    rcases D.checked hx' hy' hz' h.1 h.2 with e | ⟨h₁, h₂, h₃, h₄⟩
    · exact Or.inl e
    · exact Or.inr ⟨h₁, h₂, Prod.ext h₁ h₃, Prod.ext h₂ h₄⟩

variable (hv : 0 < v) (V : Global cap)

lemma count (i n : ℕ) (hn : 0 < n)
    (h : (i, n) ∈ D.rows.map (fun r => (r.1, r.2.length))) :
    Bound V (D.frame hv) [i] (n * (if bit i = 0 then v else 1)) := by
  apply leaf V (D.frame hv) i n hn
  change (i, n) ∈ D.tagged.map _
  simpa only [tagged, List.map_map, Function.comp_def, List.length_map] using h

lemma inside {l : List ℕ} {a : ℝ} (ha : 0 < a) (h : Bound V (D.frame hv) l a) :
    Region.Has V (host (graph v)) (D.slice l) a := by
  obtain ⟨W, e⟩ := h
  refine ⟨ha, W.graph, e, ⟨fun i => Base.read (W.word i), ?_, fun _ _ _ g => g, fun _ => rfl⟩⟩
  intro i
  obtain ⟨xs, hxs, hw⟩ := W.listed i
  obtain ⟨he, hx⟩ := D.untag hxs hw
  exact ⟨_, W.tags i, _, hx, by rw [← he]; rfl⟩

end ArmTable

def move (a : Shift) (x : Fin 6 → Trit) (k : Fin 6) :=
  x k + (if k = 0 then a.1 else if k = 1 then a.2 else 0)

lemma relocate {a b c d e f : Shift} {x y z : Fin 6 → Trit}
    (h : ∀ k, C3 (move a x k) (move b y k) (move c z k)) (he : d + e + f = a + b + c) :
    ∀ k, C3 (move d x k) (move e y k) (move f z k) := by
  have h₁ : d.1 + e.1 + f.1 = a.1 + b.1 + c.1 := congrArg Prod.fst he
  have h₂ : d.2 + e.2 + f.2 = a.2 + b.2 + c.2 := congrArg Prod.snd he
  intro k
  specialize h k
  simp only [move, C3] at h ⊢
  split_ifs at h ⊢
  · convert h using 1
    calc
      _ = x k + y k + z k + (d.1 + e.1 + f.1) := by abel
      _ = _ := by rw [h₁]; abel
  · convert h using 1
    calc
      _ = x k + y k + z k + (d.2 + e.2 + f.2) := by abel
      _ = _ := by rw [h₂]; abel
  · exact h

/-- Equal translations cancel in a zero-sum triple. -/
lemma unmove (a : Shift) {x y z : Fin 6 → Trit}
    (h : ∀ k, C3 (move a x k) (move a y k) (move a z k)) : ∀ k, C3 (x k) (y k) (z k) := by
  have e : (0 : Shift) + 0 + 0 = a + a + a := by rw [three_shifts, three_shifts]
  simpa only [move, Prod.fst_zero, Prod.snd_zero, ite_self, add_zero] using relocate h e

end Shannon.Axial.Base
