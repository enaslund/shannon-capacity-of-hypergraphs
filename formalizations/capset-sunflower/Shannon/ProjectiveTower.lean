module

public import Shannon.ProjectiveAverage
public import Shannon.FanoSquare

@[expose] public section

/-!
# A full upper selector from finite binary spaces

At step n the point graph has dimension n+1 and the flag graph
has ambient dimension n+2. We need only the existence of a space
realizing both lower bounds. This keeps the dimension out of types
during numerical evaluation.
-/

noncomputable section
namespace Shannon.Layer.Active.Projective
open Tensor Target Flags
open scoped Classical

variable (V : Global cap)

/-- The 38 cells in the square of the Fano plane give this point price. -/
def fano := Real.sqrt (S V (S V 16 12) (K V 4 4 2))

private lemma fano_le : fano V ≤ 7 := by
  let B := F × F × F
  refine (Fano.bound V (E := B) (by decide)).trans ?_
  have h : nz B = Finset.univ.erase (0 : B) := by ext; simp
  have c : (nz B).card = 7 := by rw [h]; decide
  simpa [points, value, cost, c] using ((block (point B) (nz B)).upper V (fun _ => zero_le_one))

/-- A hyperplane split suffices at every step. In dimension three
we also have the square construction. -/
def pt : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    let a := S V (2 ^ (n + 1)) (pt n)
    if n = 1 then max a (fano V) else a

lemma le_pt (n : ℕ) : S V (2 ^ (n + 1)) (pt V n) ≤ pt V (n + 1) := by
  rw [pt]
  split <;> simp

def total : ℕ → ℝ
  | 0 => 4
  | n + 1 =>
    let t := total n + pt V n
    4 * A V 1 t t

theorem pt_bounds (n : ℕ) : 0 < pt V n ∧ pt V n ≤ 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => norm_num [pt]
  | succ n ih =>
    have h := ordered.upper V (w := ![(2 : ℝ) ^ (n + 1), pt V n])
      (by intro i; fin_cases i; exact (by positivity : (0 : ℝ) ≤ 2 ^ (n + 1)); exact ih.1.le)
    rw [Fin.sum_univ_two] at h
    change S V _ _ ≤ 2 ^ (n + 1) + pt V n at h
    refine ⟨lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 ^ (n + 1))
      ((ordered.lower V ![2 ^ (n + 1), pt V n] 0).trans (le_pt V n)), ?_⟩
    have up : S V (2 ^ (n + 1)) (pt V n) ≤ 2 ^ (n + 1 + 1) - 1 := by
      rw [pow_succ _ (n + 1)]
      linarith
    rw [pt]
    split
    · subst n
      exact max_le up (by norm_num; exact fano_le V)
    · exact up

lemma extend {E : Type} [AddCommGroup E] [Module F E] [Fintype E] {n : ℕ}
    (size : Fintype.card E = 2 ^ (n + 1)) (u : pt V n ≤ points V E) :
    pt V (n + 1) ≤ points V (F × E) := by
  have h : S V (2 ^ (n + 1)) (pt V n) ≤ points V (F × E) := by
    refine le_trans ?_ (point_step V E)
    rw [size, Nat.cast_pow, Nat.cast_ofNat]
    apply ordered.mono V
    · intro i; fin_cases i; exact
        (by positivity : (0 : ℝ) ≤ 2 ^ (n + 1)); exact (pt_bounds V n).1.le.trans u
    intro i; fin_cases i; exact le_rfl; exact u
  rw [pt]
  split
  · subst n
    exact max_le h (Fano.bound V (by rw [Fintype.card_prod, size]; decide))
  · exact h

theorem total_bounds (n : ℕ) : 0 < total V n ∧ total V n ≤
  (2 ^ (n + 2) : ℝ) ^ 2 / 2 - 2 ^ (n + 2) := by
  induction n with
  | zero => norm_num [total]
  | succ n ih =>
    have p := pt_bounds V n
    have g := pair_le V one_pos (add_pos ih.1 p.1)
    rw [total]
    constructor
    · exact mul_pos (by norm_num) (lt_of_lt_of_le one_pos
        (signed.lower V ![1, total V n + pt V n, total V n + pt V n] 0))
    · rw [pow_succ _ (n + 2), pow_succ _ (n + 1)]
      rw [pow_succ _ (n + 1)] at ih
      linarith

private structure Realized (n : ℕ) where
  E : Type
  [group : AddCommGroup E]
  [space : Module F E]
  [finite : Fintype E]
  [nontrivial : Nontrivial E]
  size : Fintype.card E = 2 ^ (n + 1)
  first : pt V n ≤ points V E
  second : total V n ≤ rays V E

attribute [local instance] Realized.group Realized.space Realized.finite Realized.nontrivial

private def build : (n : ℕ) → Realized V n
  | 0 => by
    let Z := Fin 0 → F
    have z : Fintype.card Z = 1 := Fintype.card_unique
    refine ⟨F × Z, ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, z, show Fintype.card F = 2 from ZMod.card 2]; rfl
    · refine le_trans ?_ (point_step V Z)
      rw [z, pt, Nat.cast_one]
      exact ordered.lower V ![1, points V Z] 0
    · exact (signed.lower V _ 0).trans (ray_step V Z)
  | n + 1 => by
    let h := build n
    refine ⟨F × h.E, ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, h.size, show Fintype.card F = 2 from ZMod.card 2, pow_succ _ (n + 1),
        Nat.mul_comm]
    · exact extend V h.size h.first
    · refine le_trans ?_ (ray_step V h.E)
      rw [total]
      let t := total V n + pt V n
      have ht : 0 ≤ t := (add_pos (total_bounds V n).1 (pt_bounds V n).1).le
      have scale : 4 * A V 1 t t = A V 4 (4 * t) (4 * t) := by
        rw [A, A, ← signed.scale V _ (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1
        funext i
        fin_cases i <;> simp
      rw [scale]
      have u : 4 * t ≤ 4 * rays V h.E + 4 * points V h.E := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (add_le_add h.second h.first) (by norm_num)
      exact A_mono V _ _ _ _ _ (by norm_num) (by positivity) (by positivity) u u

def fraction (n : ℕ) := total V n / (2 ^ (n + 2) : ℝ) ^ 2

lemma range (n : ℕ) : 0 < fraction V n ∧ fraction V n ≤ 1 / 2 := by
  have p := total_bounds V n
  refine ⟨div_pos p.1 (by positivity), (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [p.2, show (0 : ℝ) < 2 ^ (n + 2) by positivity]

theorem full (n : ℕ) (ι : Type) [Fintype ι] :
    Valued (E := ι → F) (γ := Unit) V 1 (fun _ _ => True) (fraction V n) := by
  let h := build V n
  refine (select V ι h.E).weaken ?_
  rw [Fintype.card_prod, h.size, show Fintype.card F = 2 from ZMod.card 2, Nat.mul_comm,
    ← pow_succ, Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right h.second (by positivity)

end Shannon.Layer.Active.Projective
