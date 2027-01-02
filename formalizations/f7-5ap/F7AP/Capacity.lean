module

public import F7AP.Definitions
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Positivity

/-!
# Finite codes for reflexive five-place relations

A finite code can be repeated to give codes at all lengths with a
constant loss. Conversely any polynomial loss disappears at capacity.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five
open Filter Topology

abbrev Row (α : Type) := Fin 5 → α

def Same {α : Type} (f : Row α) := ∀ i, f i = f 0

structure Model (α : Type) where
  edge : FiveRel α
  diag : ∀ a, edge (fun _ => a)

variable {α β ι : Type} {n : ℕ} {X : Model α}

/-- An arbitrary finite index type keeps products and restrictions simple. -/
structure Code (X : Model α) (n : ℕ) where
  Idx : Type
  [fin : Fintype Idx]
  word : Idx → Fin n → α
  valid : IsCode X.edge word

attribute [instance] Code.fin

def Code.size (C : Code X n) : ℝ := Fintype.card C.Idx

theorem Code.nonneg (C : Code X n) : 0 ≤ C.size := Nat.cast_nonneg _

theorem Code.injective (C : Code X n) : Function.Injective C.word := by
  intro a b hab
  let t : Row C.Idx := fun i => if i = 0 then a else b
  have h (i) : C.word (t i) = C.word a := by unfold t; split <;> simp [hab]
  have he (j) : X.edge (fun i => C.word (t i) j) := by simp only [h]; exact X.diag _
  simpa [t] using (C.valid t he 1).symm

namespace Model
variable (X)

/-- The value used throughout the proof is ordinary, unweighted capacity. -/
def val := capacity X.edge

theorem rates_nonempty : (rates X.edge).Nonempty :=
  ⟨_, 1, by decide, Empty, inferInstance, fun x => x.elim,
    fun t => (t 0).elim, rfl⟩

theorem val_le {y : ℝ} (hy : 0 ≤ y)
    (h : ∀ n, 0 < n → ∀ C : Code X n, C.size ≤ y ^ n) : X.val ≤ y := by
  apply csSup_le X.rates_nonempty
  rintro r ⟨n, hn, ι, f, w, hw, rfl⟩
  apply le_of_pow_le_pow_left₀ hn.ne' hy
  rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne']
  exact h n hn ⟨ι, w, hw⟩

theorem approximate {b : ℝ} (hb : 0 < b) (h : b < X.val) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ C : Code X n, c * b ^ n ≤ C.size := by
  obtain ⟨_, ⟨m, hm, ι, f, w, hw, rfl⟩, hr⟩ :=
    exists_lt_of_lt_csSup X.rates_nonempty h
  have gain := pow_lt_pow_left₀ hr hb.le hm.ne'
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hm.ne'] at gain
  have hp := lt_trans (pow_pos hb m) gain
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (Nat.cast_pos.mp hp)
  let B := max b 1
  have hB : 1 ≤ B := le_max_right _ _
  have hpB : 0 < B := zero_lt_one.trans_le hB
  refine ⟨(B ^ m)⁻¹, by positivity, fun n => ?_⟩
  let q := n / m
  let e : Fin q × Fin m ↪ Fin n := finProdFinEquiv.toEmbedding.trans
    (Fin.castLEEmb (Nat.div_mul_le_self n m))
  let v (x : Fin q → ι) := Function.extend e (fun i => w (x i.1) i.2) (fun _ => w a ⟨0, hm⟩)
  have read x i j : v x (e (i, j)) = w (x i) j := e.injective.extend_apply _ _ _
  have hv : IsCode X.edge v := by
    intro t h i
    funext l
    exact hw (fun r => t r l) (fun j => by simpa only [read] using h (e (l, j))) i
  refine ⟨⟨_, v, hv⟩, ?_⟩
  change (B ^ m)⁻¹ * b ^ n ≤ (Fintype.card (Fin q → ι) : ℝ)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_mul_le_iff₀ (by positivity)]
  calc
    b ^ n = b ^ (n % m) * (b ^ m) ^ q := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≤ _ := mul_le_mul
      ((pow_le_pow_left₀ hb.le (le_max_left b 1) _).trans
        (pow_le_pow_right₀ hB (Nat.mod_lt _ hm).le))
      (pow_le_pow_left₀ (by positivity) gain.le q) (by positivity) (by positivity)

variable [Fintype α]

theorem bounded : BddAbove (rates X.edge) := by
  refine ⟨(Fintype.card α : ℝ), ?_⟩
  rintro _ ⟨n, hn, ι, f, w, hw, rfl⟩
  let C : Code X n := ⟨ι, w, hw⟩
  have hi := Fintype.card_le_of_injective C.word C.injective
  rw [Fintype.card_fun, Fintype.card_fin] at hi
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne']
  exact_mod_cast hi

theorem nonneg : 0 ≤ X.val := by
  obtain ⟨r, hr⟩ := X.rates_nonempty
  have h := le_csSup X.bounded hr
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hr
  exact (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans h

theorem one_le [Nonempty α] : 1 ≤ X.val := by
  have h : (1 : ℝ) ∈ rates X.edge := by
    refine ⟨1, by decide, Unit, inferInstance, fun _ _ => Classical.arbitrary α,
      fun _ _ _ => Subsingleton.elim _ _, by simp⟩
  exact le_csSup X.bounded h

end Model

theorem Code.size_le [Fintype α] (C : Code X n) (hn : 0 < n) : C.size ≤ X.val ^ n := by
  have h : C.size ^ (n⁻¹ : ℝ) ≤ X.val :=
    le_csSup X.bounded ⟨n, hn, C.Idx, inferInstance, C.word, C.valid, rfl⟩
  have q := pow_le_pow_left₀ (Real.rpow_nonneg C.nonneg _) h n
  rwa [Real.rpow_inv_natCast_pow C.nonneg hn.ne'] at q

/-- A polynomial multiplicity does not affect the base of exponential growth. -/
theorem exp_le {a b c C : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (d : ℕ)
    (h : ∀ n : ℕ, 0 < n → c * a ^ n ≤ C * n ^ d * b ^ n) : a ≤ b := by
  by_contra! hab
  have ha := hb.trans_lt hab
  by_cases hb' : b = 0
  · have h1 := h 1 (by decide)
    simp [hb'] at h1
    exact (mul_pos hc ha).not_ge h1
  have bp := lt_of_le_of_ne' hb hb'
  have t := (tendsto_pow_const_div_const_pow_of_one_lt d ((one_lt_div bp).mpr hab)).const_mul C
  obtain ⟨n, hn, hlt⟩ := ((eventually_gt_atTop 0).and
    (t.eventually (gt_mem_nhds (show C * 0 < c by simpa)))).exists
  rw [div_pow, div_div_eq_mul_div, ← mul_div_assoc, div_lt_iff₀ (by positivity),
    ← mul_assoc] at hlt
  exact hlt.not_ge (h n hn)

/-- Transfer an upper bound with a fixed polynomial overhead to capacity. -/
theorem Model.val_le_poly {b C : ℝ} (hb : 0 ≤ b) (d : ℕ)
    (h : ∀ n, 0 < n → ∀ D : Code X n, D.size ≤ C * n ^ d * b ^ n) : X.val ≤ b := by
  by_contra! hc
  obtain ⟨r, hr, ht⟩ := exists_between hc
  obtain ⟨c, hp, H⟩ := X.approximate (hb.trans_lt hr) ht
  refine hr.not_ge (exp_le hp hb d (C := C) fun n hn => ?_)
  obtain ⟨D, hD⟩ := H n
  exact hD.trans (h n hn D)

/-- Decompose a code by a finite label. -/
theorem size_fibers [Fintype ι] [DecidableEq ι] (C : Code X n) (π : C.Idx → ι) {b : ℝ}
    (h : ∀ i, (Fintype.card {a // π a = i} : ℝ) ≤ b) :
    C.size ≤ Fintype.card ι * b := by
  classical
  unfold Code.size
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv π).symm, Fintype.card_sigma, Nat.cast_sum]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq (by simp)

end Shannon.Five
