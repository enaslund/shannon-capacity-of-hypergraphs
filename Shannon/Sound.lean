module

public import Shannon.Read

@[expose] public section

/-!
# Soundness of the complete row language
Every sequence of rows gives a nonpositive linear combination. The
separate aggregate checks measure how strong that inequality is.
-/
namespace Shannon.Ledger
open Tensor (Global)
open Target

lemma weighted_sum (φ : ℕ → ℝ) (entry : Line → Expr)
    (H : ∀ l, value φ (entry l) ≤ 0) (s : List Row) :
    total φ (rows entry s) ≤ 0 := by
  rw [rows_eq]
  unfold total
  have aux (L : List ℝ) (H : ∀ x ∈ L, x ≤ 0) : L.sum ≤ 0 := by
    induction L with
    | nil => simp
    | cons a l ih =>
      rw [List.sum_cons]
      exact add_nonpos (H a List.mem_cons_self) (ih (fun x hx => H x (List.mem_cons_of_mem a hx)))
  apply aux
  intro y hy
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  simp only [weighted,value_scale,cast_frac]
  exact mul_nonpos_of_nonneg_of_nonpos (by unfold freq; positivity) (H _)

theorem sun_valid (s : List Row) (V : Global (Binary.sun 1)) (h x : ℝ → ℝ)
    (M : MinProfile (Binary.s V) h x) :
    total (prices h x (rightBound (Binary.s V 1)) 0 0 0 0 0) (rows sunEntry s) ≤ 0 := by
  let G := good_prices M (rightBound (Binary.s V 1)) 0 0 0 0 0
  have F := sunFactor_ok V M
  apply weighted_sum
  intro l
  unfold sunEntry
  split
  · simp only [sunProduct]
    split
    · exact bRow_le G (fun j => F _) (F _) (F _) _ _ _
    · exact nRow_le G (fun j => F _) (F _) (fun j => F _) _ _
  exact sunCmp_sound V M _ _

/-- Net bits per unit of target weight, independent of any proposed bound. -/
def score (s : State) (charge : ℚ) : ℚ :=
  let xs := inputs s.profile
  match Sweep.check D K xs with
  | some z => if 0 < -s.target then (s.c + lower xs.length z - charge) / (-s.target) else 0
  | none => 0

theorem score_le {h x : ℝ → ℝ} {T : ℝ} (P : ProfileInequalities h x) (hT : 0 ≤ T)
    (s : State) (charge : ℚ)
    (hs : (s.c:ℝ) + mapValue h x s.profile + (s.target:ℝ) * T ≤ charge) :
    (score s charge : ℝ) ≤ T := by
  unfold score
  dsimp only
  split
  next z he =>
    split
    next ht =>
      have hp : (lower (inputs s.profile).length z : ℝ) ≤ mapValue h x s.profile := by
        apply passes_sound P
        simp only [passes, he, decide_eq_true_eq, le_refl]
      rw [Rat.cast_div, div_le_iff₀ (by exact_mod_cast ht : (0:ℝ) < ↑(-s.target))]
      push_cast
      linarith only [hs,hp]
    next => simpa using hT
  next => simpa using hT

end Shannon.Ledger
