module

public import Shannon.PointCells
public import Shannon.FiniteTree

@[expose] public section

/-!
# Interpreting binary point tables as finite quotient trees

Both tables use the same interpretation. Every cell contains at most
one origin. A leaf is assigned its exact common weight, either one or t.
-/

noncomputable section
namespace Shannon.Target.Points.Cells

open Tensor FiniteTree
open scoped NNReal

def point (t : ℝ) := (model 3).graph (w 3 t) (w_pos (by decide) t)
def host (t : ℝ) := Signed.product (point t) (point t)

theorem host_price (V : Global cap) (t : ℝ) : V.val (host t) = price V 3 t ^ 2 := by
  rw [V.multiply (point t) (point t) _ rfl,price,(model 3).eq V (w_pos (by decide) t),pow_two]
  rfl

def unitCost (t : ℝ) (i : ℕ) := if i = 13 ∨ i = 121 then t else 1

lemma cell_weight {L : Table} (hm : Mass L) {t : ℝ} (ht : 0 ≤ t)
    {i : ℕ} {xs : List Cell} (hi : (i,xs) ∈ L) {x : Cell} (hx : x ∈ xs) :
    ((host t).val.mass (digit x.1,digit x.2) : ℝ) = unitCost t i := by
  have h := hm _ hi _ hx
  change (x.1 = 0 ∨ x.2 = 0 ↔ i = 13 ∨ i = 121) ∧ (x.1 ≠ 0 ∨ x.2 ≠ 0) at h
  change (((w 3 t (digit x.1)).toNNReal * (w 3 t (digit x.2)).toNNReal : ℝ≥0) : ℝ) = _
  have hw (z : Fin 8) : 0 ≤ w 3 t (digit z) := by unfold w; split <;> positivity
  rw [NNReal.coe_mul,Real.coe_toNNReal _ (hw _),Real.coe_toNNReal _ (hw _)]
  simp only [w,unitCost,digit_zero,← h.1]
  by_cases h₁ : x.1 = 0 <;> by_cases h₂ : x.2 = 0 <;> simp [h₁,h₂] at h ⊢

def frame {L : Table} (hc : Check L) (hm : Mass L)
    (hn : ∀ r ∈ L,r.2.Nodup) {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ r ∈ L, origin r.1 → 0 < t) : Frame Cell where
  host := host t
  letter x := (digit x.1,digit x.2)
  leaves := L
  cost := unitCost t
  weight _ _ hi _ hx := cell_weight hm ht hi hx
  pos i xs hi := by
    unfold unitCost
    split
    · exact hp (i,xs) hi (by assumption)
    · exact zero_lt_one
  distinct := hn
  crossing := crossing
  proper := proper
  check _ _ _ _ _ _ hi hj hk _ _ _ hx hy hz h :=
    hc _ hi _ hj _ hk _ hx _ hy _ hz (col_of _ _ _ h.1) (col_of _ _ _ h.2)

def zeroFrame : Frame Cell := frame check₀ mass₀ (by decide +kernel)
  (le_refl (0:ℝ)) (by
    have h : ∀ r ∈ first, ¬origin r.1 := by unfold origin; decide +kernel
    exact fun _ hi he => (h _ hi he).elim)

def positiveFrame {t : ℝ} (ht : 0 < t) : Frame Cell :=
  frame check₁ mass₁ (by decide +kernel) ht.le (fun _ _ _ => ht)

theorem unit_zero (V : Global cap) (i n : ℕ) (hn : 0 < n)
    (hi : ¬origin i) (h : (i,n) ∈ first.map (fun r => (r.1,r.2.length))) :
    Bound V zeroFrame [i] n := by
  have he := leaf V zeroFrame i n hn h
  change Bound V zeroFrame [i] (n * unitCost 0 i) at he
  unfold origin at hi
  rwa [unitCost,ite_eq_right hi,mul_one] at he

theorem unit_pos (V : Global cap) {t : ℝ} (ht : 0 < t) (i n : ℕ) (hn : 0 < n)
    (hi : ¬origin i) (h : (i,n) ∈ second.map (fun r => (r.1,r.2.length))) :
    Bound V (positiveFrame ht) [i] n := by
  have he := leaf V (positiveFrame ht) i n hn h
  change Bound V (positiveFrame ht) [i] (n * unitCost t i) at he
  unfold origin at hi
  rwa [unitCost,ite_eq_right hi,mul_one] at he

theorem orig_pos (V : Global cap) {t : ℝ} (ht : 0 < t) (i n : ℕ) (hn : 0 < n)
    (hi : origin i) (h : (i,n) ∈ second.map (fun r => (r.1,r.2.length))) :
    Bound V (positiveFrame ht) [i] (n*t) := by
  have he := leaf V (positiveFrame ht) i n hn h
  change Bound V (positiveFrame ht) [i] (n * unitCost t i) at he
  unfold origin at hi
  rwa [unitCost,ite_eq_left hi] at he

end Shannon.Target.Points.Cells
end
