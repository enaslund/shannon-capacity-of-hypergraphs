module

public import F7AP.Forms
public import F7AP.Tables

/-!
# One padded quartic block

Once u is fixed, there are two cases. At an unmarked u the coordinates
(v, w, s) form a level set and the padding is free.
At a marked u we assign the level using the color of the padding.
The fourth difference now tests exactly the color certificate.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five

def gain (m z : ℝ) := (7^9 - m * 7^5) * z^3 + 310 * m * 7^5

namespace Block

abbrev Letter (M : U → Bool) := {y : B × T × Bool //
  form y.1 = -3 * bit y.2.2 ∧ (y.2.2 → M y.1.1)}

variable {M : U → Bool}

def body (y : Letter M) := y.val.1
def pad (y : Letter M) := y.val.2.1
def flag (y : Letter M) := y.val.2.2

def model (M : U → Bool) := (space (B × T)).pull (fun y : Letter M => (body y, pad y))

def fixed (M : U → Bool) : Model (Letter M) where
  edge t := (model M).edge t ∧ Same (fun i => (body (t i)).1)
  diag y := ⟨(model M).diag y, fun _ => rfl⟩

private theorem diff {t : Row (Letter M)} {d : B} (h : ∀ i, body (t i) = body (t 0) + slot i • d) :
    q (Q d.1) + delta (fun i => flag (t i)) = 0 :=
  levels (a := body (t 0)) (fun i => by rw [← h]; exact (t i).property.1)

theorem step {t : Row (Letter M)} (h : (model M).edge t) :
    ∃ d : U, (∀ i, (body (t i)).1 = (body (t 0)).1 + slot i • d) ∧
      q (Q d) + delta (fun i => flag (t i)) = 0 := by
  have ha : AP (fun i => (body (t i), pad (t i))) := h
  obtain ⟨d, hd⟩ := ha.fst
  exact ⟨d.1, fun i => congrArg Prod.fst (hd i), diff hd⟩

private theorem delta_zero {t : Row (Letter M)} (h : (fixed M).edge t) :
    delta (fun i => flag (t i)) = 0 := by
  obtain ⟨d, hd, he⟩ := step h.1
  have hu : d = 0 := by simpa [show slot 1 = 1 from rfl, h.2 1] using (hd 1).symm
  simpa [hu] using he

variable (M : U → Bool)

/-- Given u, v, w and a level, solve for the last coordinate. -/
def complete (u : U) (v : T) (w : P) (p : T) (e : Bool)
    (h : e → M u) : Letter M :=
  ⟨((u, v, w, -3 * bit e - (q (w + Q u) + N v)), p, e), by
    refine ⟨?_, h⟩
    simp [form, sumQ]⟩

abbrev Low := {u // ¬M u} × T × P
abbrev High := ({u // M u} × T × P) × Color

def low (a : Low M × T) :=
  complete M a.1.1.val a.1.2.1 a.1.2.2 a.2 false (by simp)

def high (a : High M) :=
  complete M a.1.1.val a.1.2.1 a.1.2.2 a.2.val (color a.2) (fun _ => a.1.1.property)

private theorem low_edge (t : Row (Low M × T)) (h : (fixed M).edge (fun i => low M (t i))) :
    ((Model.discrete (Low M)).prod (space T)).edge t := by
  have ha : AP (fun i => (body (low M (t i)), pad (low M (t i)))) := h.1
  have hs := ha.fst.rigid (y := -3 * bit false) (fun i => (low M (t i)).property.1)
  refine ⟨fun i => ?_, ha.snd⟩
  have e := hs i
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e))
    (Prod.ext (congrArg (fun b => b.2.1) e) (congrArg (fun b => b.2.2.1) e))

private theorem high_val :
    Fintype.card (High M) ≤ ((fixed M).pull (high M)).val := by
  let D := Model.discrete (High M)
  refine (D.discrete_le (fun _ h => h)).trans
    (Model.score _ D (fun y => price y.2) ?_)
  intro t h
  let f i := high M (t i)
  have ha : AP (fun i => (body (f i), pad (f i))) := h.1
  apply (color_scored (fun i => (t i).2) ha.snd (delta_zero (t := f) h)).imp
  intro hp
  have hs := ha.fst.rigid (y := -3 * bit (color (t 0).2)) (fun i => by
    rw [← show (t i).2 = (t 0).2 from hp i]
    exact (f i).property.1)
  intro i
  have e := hs i
  exact Prod.ext (Prod.ext (Subtype.ext (congrArg Prod.fst e))
    (Prod.ext (congrArg (fun b => b.2.1) e) (congrArg (fun b => b.2.2.1) e))) (hp i)

private theorem cardU : Fintype.card U = 7^4 := by simp [U, P, K, ZMod.card]

private theorem low_val :
    (7^9 - (Fintype.card {u // M u} : ℝ) * 7^5) * x^3 ≤
      ((Model.discrete (Low M)).prod (space T)).val := by
  let D := Model.discrete (Low M)
  have ht : (space T).val = x ^ 3 :=
    space_val _ (by simp [T, Module.finrank_prod]) (by decide)
  have hm : Fintype.card {u // M u} ≤ 7^4 := cardU ▸ Fintype.card_subtype_le (fun u => M u)
  have hc : (Fintype.card (Low M) : ℝ) = 7^9 - Fintype.card {u // M u} * (7 : ℝ)^5 := by
    rw [Fintype.card_prod, Fintype.card_subtype_compl, cardU, Nat.cast_mul, Nat.cast_sub hm]
    simp [T, P, K, ZMod.card]
    ring
  rw [← hc, ← ht]
  exact (mul_le_mul_of_nonneg_right (D.discrete_le (fun _ h => h))
    (space T).nonneg).trans (D.prod_le _)

theorem contribution :
    gain (Fintype.card {u // M u}) x ≤ (fixed M).val := by
  have hc : (Fintype.card (High M) : ℝ) = 310 * Fintype.card {u // M u} * (7 : ℝ)^5 := by
    simp only [High, Fintype.card_prod, color_count, Nat.cast_mul]
    simp [K, ZMod.card]
    ring
  unfold gain
  rw [← hc]
  refine (add_le_add (low_val M) (high_val M)).trans ?_
  refine Model.separated _ _ _ (low M) (high M)
    (fun y => decide (¬ M (body y).1)) ?_ ?_ ?_ (low_edge M) (fun _ h => h)
  · exact fun a => decide_eq_true a.1.1.property
  · exact fun a => decide_eq_false (not_not.mpr a.1.1.property)
  · intro t h i
    exact congrArg (fun u => decide (¬ M u)) (h.2 i)

theorem upper : (model M).val ≤ x^13 := by
  refine ((space (B × T)).pull_le _).trans_eq ?_
  exact space_val _ (by simp [B, U, P, T, Module.finrank_prod]) (by decide)

end Block
end Shannon.Five
