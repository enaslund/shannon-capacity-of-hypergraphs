module

public import F5Lines.Roles

/-!
# Realizing the four roles

In the fourteen-word block the first coordinate in the list is the
distinguished one. Swapping the first two coordinates gives the other
orientation and preserves the combinatorial check.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines.Table
open Box Finset

variable {a b c f : ℝ} (V : Price)

theorem realize {n : ℕ} (G : Box) (s : Fin n → G.A) (r : Fin n → D)
    (rule : ∀ x : Row → Fin n, G.rel (s ∘ x) → Flat x ∨ mixed (r ∘ x))
    (sums : ∀ j, ∑ i, (if r i = j then G.wt (s i) else 0) = w a b c f j) :
    V.v (block a b c f) ≤ V.v G := by
  let K := G.pull s
  have h : V.v (K.sub (fun _ => True)) ≤ V.v K :=
    V.mono ⟨Subtype.val, fun _ => id, fun _ => le_rfl⟩
  refine le_trans ?_ (h.trans (V.mono (G.includeMap s)))
  refine V.split K signed (fun _ => True) r _ ?_ ?_
  · intro x hx _
    exact (rule x hx).imp_left fun e i j => congrArg r (e i j)
  · intro j
    change D at j
    let p (i : Fin n) := True ∧ r i = j
    have hp (x : Row → Fin n) (hx : K.rel x) (e : ∀ i, p (x i)) : Flat x :=
      (rule x hx).resolve_right fun he => pure he fun i k => (e i).2.trans (e k).2.symm
    let d : DecidablePred p := fun i => inferInstanceAs (Decidable (True ∧ r i = j))
    have hs := @Price.part V K p d hp
    rw [← sums]
    refine le_trans ?_ hs
    change (∑ i, if r i = j then G.wt (s i) else 0) ≤
      ∑ i, if p i then G.wt (s i) else 0
    simp [p]

def tiny : Fin 3 → F := ![1, 4, 0]
def group₀ : Fin 3 → D := ![0, 1, 2]

theorem seed : V.v (block 1 1 1 0) ≤ V.v zeroSum := by
  refine realize V zeroSum tiny group₀ ?_ ?_
  · have hh : multisets (n := 3) (fun x => !(zero (tiny ∘ x)) || same x ||
        mixedB (group₀ ∘ x)) = true := by decide +kernel
    intro x hx
    have h := test hh x
    have eq (p : Bool) : (!p) = true ↔ ¬p = true := by cases p <;> decide
    simp only [Bool.or_eq_true, eq, zero_iff, same_iff, mixed_iff, z_perm,
      flat_sort, mixed_perm] at h
    exact or_assoc.mp h |>.resolve_left (not_not.mpr hx)
  · intro i
    change (∑ j, if group₀ j = i then (1:ℝ) else 0) = _
    fin_cases i <;> norm_num [Fin.sum_univ_three, group₀, w]

abbrev Idx := Fin 14

def group : Idx → D := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3]

def one : Idx → D := ![0, 1, 2, 3, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1]
def two : Idx → D := ![0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 1, 0]
def three : Idx → D := ![0, 1, 0, 1, 0, 1, 2, 3, 1, 0, 1, 0, 1, 0]

def proper (x : Row → Idx) :=
  !(zero ((digit ∘ one) ∘ x)) || !(zero ((digit ∘ two) ∘ x)) ||
    !(zero ((digit ∘ three) ∘ x)) || same x || mixedB (group ∘ x)

set_option maxHeartbeats 6000000 in
private theorem checked : multisets proper = true := by
  simp only [multisets, proper, zero, same, mixedB, tally, Function.comp_apply, Matrix.cons_val]
  decide +kernel

theorem rule (x : Row → Idx) (h₁ : Z ((digit ∘ one) ∘ x)) (h₂ : Z ((digit ∘ two) ∘ x))
    (h₃ : Z ((digit ∘ three) ∘ x)) : Flat x ∨ mixed (group ∘ x) := by
  have h := test checked x
  have eq (p : Bool) : (!p) = true ↔ ¬p = true := by cases p <;> decide
  simp only [proper, Bool.or_eq_true, eq, zero_iff, same_iff, mixed_iff, z_perm,
    flat_sort, mixed_perm, h₁, h₂, h₃, not_true_eq_false, false_or] at h
  exact h

variable {h l e x y : ℝ}

abbrev grid (h l e x v y : ℝ) := H h l e ⊗₅ zeroSum ⊗₅ H x v y

def place (u v : Idx → D) (h l e x r y) (i : Idx) : (grid h l e x r y).A :=
  (u i, digit (v i), three i)

theorem gridWeight (u v : Idx → D) {r : ℝ} (hh : 0 ≤ h) (hl : 0 ≤ l) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hy : 0 ≤ y) (i : Idx) :
    (grid h l e x r y).wt (place u v h l e x r y i) =
      w4 h l e (u i) * w4 x r y (three i) := by
  have nn {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (j) : 0 ≤ w4 a b d j := by
    fin_cases j <;> first | exact ha | exact hb | exact hd
  change max (w4 h l e (u i)) 0 * (1 * max (w4 x r y (three i)) 0) = _
  rw [max_eq_left (nn hh hl he _), max_eq_left (nn hx hr hy _), one_mul]

theorem groups (p : Idx → ℝ) (j : D) :
    (∑ i, if group i = j then p i else 0) =
      w (p 0 + (p 1 + (p 2 + p 3))) (p 4 + (p 5 + (p 6 + p 7)))
        (p 8 + (p 9 + (p 10 + p 11))) (p 12 + p 13) j := by
  rw [← sum_filter]
  have gr : ∀ i, univ.filter (fun j => group j = i) =
      ![({0, 1, 2, 3}:Finset Idx), {4, 5, 6, 7}, {8, 9, 10, 11}, {12, 13}] i := by decide +kernel
  rw [gr]
  fin_cases j <;> simp only [w, Fin.reduceFinMk, Matrix.cons_val]
  all_goals
    repeat rw [sum_insert (by decide)]
    rw [sum_singleton]

theorem odd (hh : 0 ≤ h) (hl : 0 ≤ l) (he : 0 ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    V.v (block (2*x*(h+l)) (2*x*e+y*(h+l)) (2*x*(h+l)) (x*(h+l))) ≤
      V.v (H h l e) * (V.v zeroSum * V.v (H x x y)) := by
  rw [← V.prod, ← V.prod]
  refine realize V (grid h l e x x y) (place two one h l e x x y) group
    (fun i hi => rule _ hi.2.1 hi.1 hi.2.2) ?_
  intro j
  simp_rw [gridWeight two one hh hl he hx hx hy]
  rw [groups]
  fin_cases j <;> norm_num [w, w4, two, three] <;> ring

theorem even (hh : 0 ≤ h) (hl : 0 ≤ l) (he : 0 ≤ e) :
    V.v (block (h^2+l^2+e*(h+l)) (h^2+l^2+e*(h+l)) ((h+l)^2) (2*h*l)) ≤
      V.v (H h l e) * (V.v zeroSum * V.v (H h l e)) := by
  rw [← V.prod, ← V.prod]
  refine realize V (grid h l e h l e) (place one two h l e h l e) group
    (fun i hi => rule _ hi.1 hi.2.1 hi.2.2) ?_
  intro j
  simp_rw [gridWeight one two hh hl he hh hl he]
  rw [groups]
  fin_cases j <;> norm_num [w, w4, one, three] <;> ring

end Shannon.Lines.Table
