module

public import Shannon.Target

@[expose] public section

/-!
# Two elementary quotient bounds

Two blocks whose quotient has only diagonal triples contribute
the sum of their weights. Splitting off one ternary coordinate at
a time bounds the value of n coordinates by Θ(C₃)ⁿ.
-/

noncomputable section
namespace Shannon.Target
open Tensor
namespace Seven

def sumModel : Model (Fin 2) := ⟨fun i j k => i = j ∧ j = k, fun _ => ⟨rfl, rfl⟩⟩

theorem sum_lower {T : Graph} (V : Global T) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    a + b ≤ sumModel.price V ![a, b] := by
  let G := sumModel.graph ![a, b] ⟨0, ha⟩
  have hw : IsCode G.val.H (fun i : Fin 2 => fun _ : Fin 1 => i) := fun _ _ _ h => h 0
  rw [sumModel.eq V ⟨0, ha⟩]
  simpa [G, Model.graph, Fin.sum_univ_two, max_eq_left ha.le, max_eq_left hb]
    using V.code_bound G (by decide : 0 < 1) _ hw

def power (n : ℕ) : Graph :=
  ⟨⟨Fin n → Fin 3, fun x y z => ∀ i, C3 (x i) (y i) (z i),
    fun _ _ => C3_diag _, fun _ => 1⟩, fun _ => 0, zero_lt_one⟩

private def first (n : ℕ) :
    Weighted.Reading (power (n + 1)).val (Signed.product (power n) cap).val where
  word x := (fun i : Fin n => x i.succ, x 0)
  projects x y z h := by
    intro i
    refine Fin.cases h.2 (fun j => h.1 j) i
  weights x := by
    change 1 * (cap.val.mass (x 0)) = 1
    have he : ∀ i : Fin 3, cap.val.mass i = 1 := by
      intro i
      fin_cases i <;> simp [cap, Model.graph]
    rw [he, one_mul]

theorem power_bound (V : Global cap) (n : ℕ) :
    V.val (power n) ≤ capacity C3 ^ n := by
  induction n with
  | zero =>
    refine (V.bounds _).2.trans ?_
    change (∑ _ : Fin 0 → Fin 3, (1 : ℝ)) ≤ _
    simp
  | succ n ih =>
    refine (V.transport _ _ (first n)).trans ?_
    rw [V.multiply (power n) cap _ rfl, pow_succ, exact_cap V]
    exact mul_le_mul_of_nonneg_right ih ((V.pos cap).le.trans_eq (exact_cap V))

end Seven
end Shannon.Target
