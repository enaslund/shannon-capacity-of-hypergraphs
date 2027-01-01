module

public import Shannon.RegionNode
public import Shannon.Contacts

@[expose] public section

/-!
# Weighted ternary lines and squares

Any two letters may be grouped as the doubled letter of an ordered
position. Cyclically averaging all three weights also gives a supporting
plane at the unit line.
-/

noncomputable section
namespace Shannon.Axial.Trit
open Tensor Target Region

variable {T : Graph} (V : Global T) {a b c d e f : ℝ}

lemma pos (ha : 0 < a) (b c : ℝ) : 0 < K V a b c :=
  ha.trans_le (ternary.lower V ![a, b, c] 0)

lemma mono (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (ha : a ≤ d) (hb : b ≤ e) (hc : c ≤ f) : K V a b c ≤ K V d e f := by
  apply ternary.mono V
  all_goals intro i; fin_cases i <;> assumption

lemma scale {r : ℝ} (hr : 0 ≤ r) (a b c : ℝ) :
    K V (r * a) (r * b) (r * c) = r * K V a b c := by
  rw [K, K, ← ternary.scale V _ hr]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Giving each letter the reciprocal of the capacity normalizes the line. -/
lemma uniform (V : Global cap) :
    K V (capacity C3)⁻¹ (capacity C3)⁻¹ (capacity C3)⁻¹ = 1 := by
  have h : 0 < capacity C3 := zero_lt_one.trans_le (one_le_capacity C3_diag)
  simpa only [mul_one, K_unit, inv_mul_cancel₀ h.ne'] using scale V (inv_nonneg.mpr h.le) 1 1 1

lemma group (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    S V (a + b) c ≤ K V a b c := by
  let D : Host (Fin 3) := ⟨C3, ![a, b, c]⟩
  have leaf (i : Fin 3) : Has V D (fun x => x = i) (D.w i) :=
    point rfl (by fin_cases i <;> assumption) rfl
  have h : Has V D (fun x => x ≠ 2) (a + b) := by
    refine pair (s := false) (leaf 0) (leaf 1) (by simp) (by simp) ?_
    change ∀ i j k : Fin 2, ∀ x y z : Fin 3, _ → _ → _ → C3 x y z → _
    unfold split C3
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> decide
  have g : Has V D (fun _ => True) (S V (a + b) c) := by
    rw [ordered_value V _ _ hc]
    refine pair (s := true) h (leaf 2) (by simp) (by simp) ?_
    change ∀ i j k : Fin 2, ∀ x y z : Fin 3, _ → _ → _ → C3 x y z → _
    unfold split C3 S2
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> decide
  rw [K, ternary.eq V ⟨0, ha⟩]
  refine g.bound _ id (fun _ _ _ _ _ _ h => h) ?_
  intro x _
  exact Real.coe_toNNReal _ (show 0 ≤ ![a, b, c] x by fin_cases x <;> simp [ha.le, hb.le, hc.le])

theorem plane (V : Global cap) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    capacity C3 * ((a + b + c) / 3) ≤ K V a b c := by
  have h : K V (a + b + c) (a + b + c) (a + b + c) ≤ K V a b c + K V (b + c) (c + a) (a + b) := by
    apply ternary.combine V
    all_goals intro i; fin_cases i <;> simp <;> linarith
  have h' : K V (b + c) (c + a) (a + b) ≤ K V b c a + K V c a b := by
    apply ternary.combine V
    all_goals intro i; fin_cases i <;> simp <;> linarith
  have e := scale V (show 0 ≤ a + b + c by positivity) 1 1 1
  rw [mul_one, K_unit] at e
  rw [e] at h
  rw [K_rotate V b c a, K_rotate V a b c] at h'
  linarith

end Shannon.Axial.Trit

/-!
## Quotients of a ternary square

Project two independent ternary factors to the difference of their
letters. Each fiber is again a ternary line. Reversing the second
factor gives the sum projection as well.
-/

namespace Shannon.Axial.Trit
open Tensor Target

variable {T : Graph} (V : Global T) {a b c d e f : ℝ}

private theorem project {u v : Fin 3 → ℝ} (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) :
    ternary.price V (fun j => ternary.price V (fun i => u i * v (i + j))) ≤
    ternary.price V u * ternary.price V v := by
  let w := fun (j i : Fin 3) => u i * v (i + j)
  have hw (i j) : 0 < w j i := mul_pos (hu _) (hv _)
  let z (j : Fin 3) := ternary.price V (w j)
  have hz (j) : 0 < z j := (hw 0 j).trans_le (ternary.lower V _ 0)
  let X := ternary.graph u ⟨0, hu 0⟩
  let Y := ternary.graph v ⟨0, hv 0⟩
  let B (i : Fin 3) := ternary.graph (w i) ⟨0, hw 0 i⟩
  let Q := ternary.graph z ⟨0, hz 0⟩
  rw [ternary.eq V (w := u) ⟨0, hu 0⟩, ternary.eq V (w := v) ⟨0, hv 0⟩,
    ← V.multiply _ _ (Signed.product X Y) rfl]
  change ternary.price V z ≤ _
  rw [ternary.eq V ⟨0, hz 0⟩]
  let plus (i j : Fin 3) := i + j
  refine V.quotient (Signed.product X Y) Q B ⟨fun j i => (i, plus i j), ?_, ?_, ?_⟩ ?_
  · change ∀ j k l x y z : Fin 3, C3 x y z ∧ C3 (x + j) (y + k) (z + l) → C3 j k l
    unfold C3
    decide +kernel
  · exact fun _ _ _ _ h => h.1
  · intro j i
    change (u i).toNNReal * (v (plus i j)).toNNReal = (u i * v (plus i j)).toNNReal
    exact (Real.toNNReal_mul (hu i).le).symm
  · intro i
    change ((z i).toNNReal : ℝ) ≤ V.val (B i)
    rw [Real.coe_toNNReal _ (hz i).le]
    exact (ternary.eq V ⟨0, hw 0 i⟩).le

theorem square (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    K V (K V (a * d) (b * e) (c * f)) (K V (a * e) (b * f) (c * d))
      (K V (a * f) (b * d) (c * e)) ≤ K V a b c * K V d e f := by
  refine le_trans (le_of_eq ?_) (project V (u := ![a, b, c]) (v := ![d, e, f])
    (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption))
  unfold K
  congr 1
  funext j
  fin_cases j <;> change ternary.price V _ = ternary.price V _ <;>
    congr 1 <;> funext i <;> fin_cases i <;> rfl

theorem mixed (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    K V (K V (a * e) (b * d) (c * d)) (K V (a * d) (b * e) (c * d))
      (K V (a * d) (b * d) (c * e)) ≤ K V a b c * K V d d e := by
  have h := square V ha hb hc he hd hd
  rwa [← K_rotate V e d d, K_swap_last V] at h

end Shannon.Axial.Trit
