module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Capacity and progression-free sets

Concatenating copies of a finite code gives a lower bound in every sufficiently
large dimension. We also use the uniform version with a constant prefactor.
-/

@[expose] public section
noncomputable section
namespace Shannon
open Filter Topology

/-- An ordered four-place relation, including the constant tuples in our application. -/
abbrev Weak4 (α : Type) := α → α → α → α → Prop

variable {α ι : Type} {n : ℕ}

/-- The four roles stay fixed across the coordinates of a word. -/
def IsCode4 (H : Weak4 α) (w : ι → Fin n → α) : Prop :=
  ∀ i j k l, (∀ t, H (w i t) (w j t) (w k t) (w l t)) → i = j ∧ j = k ∧ k = l

/-- Rates contributed by all finite codes of positive length. -/
def rates4 (H : Weak4 α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α),
    IsCode4 H w ∧ r = (@Fintype.card ι f : ℝ) ^ (n⁻¹ : ℝ)}

/-- Shannon capacity for an ordered four-place relation. -/
def capacity4 (H : Weak4 α) : ℝ := sSup (rates4 H)

/-- Consecutive differences agree in the field of seven elements. -/
def P74 : Weak4 (ZMod 7) := fun a b c d => a + c = b + b ∧ b + d = c + c

/-- A set contains no four-term progression with nonzero common difference. -/
def FourAPFree {G : Type} [AddCommGroup G] (s : Set G) : Prop :=
  ∀ x d, x ∈ s → x + d ∈ s → x + d + d ∈ s → x + d + d + d ∈ s → d = 0

/-- Maximum size of a four-term progression-free subset of 𝔽₇ⁿ. -/
def r74 (n : ℕ) :=
  sSup {k : ℕ | ∃ s : Set (Fin n → ZMod 7), FourAPFree s ∧ k = s.ncard}

namespace Seven
local notation "θ" => capacity4 P74
abbrev F := ZMod 7

variable {w : ι → Fin n → F}

/-- The two midpoint equations also detect repeated codewords. -/
lemma code_iff : IsCode4 P74 w ↔ Function.Injective w ∧ FourAPFree (Set.range w) := by
  constructor
  · intro h
    refine ⟨fun i j e => (h i j j j (by rw [e]; exact fun _ => ⟨rfl, rfl⟩)).1, ?_⟩
    rintro _ d ⟨i, rfl⟩ ⟨j, hj⟩ ⟨k, hk⟩ ⟨l, hl⟩
    have m := h i j k l (by
      rw [hj, hk, hl]
      intro t
      simp only [P74, Pi.add_apply]
      constructor <;> abel)
    rw [← m.1] at hj
    exact add_left_cancel (hj.symm.trans (add_zero _).symm)
  · rintro ⟨inj, free⟩ i j k l h
    have p : w i + w k = w j + w j := funext fun t => (h t).1
    have q : w j + w l = w k + w k := funext fun t => (h t).2
    have e : w i + (w j - w i) = w j := by abel
    have e' : w j + (w j - w i) = w k := by rw [← add_sub_assoc, ← p]; abel
    have e'' : w k + (w j - w i) = w l := by
      apply add_left_cancel (a := w j)
      rw [q, add_left_comm, e']
    have t := free (w i) (w j - w i) ⟨i, rfl⟩ ⟨j, e.symm⟩ ⟨k, by rw [e, e']⟩
      ⟨l, by rw [e, e', e'']⟩
    simp only [t, add_zero] at e e' e''
    exact ⟨inj e, inj e', inj e''⟩

lemma rates_bounded : BddAbove (rates4 P74) := by
  refine ⟨(Fintype.card F : ℝ), ?_⟩
  rintro r ⟨n, hn, ι, f, w, hw, rfl⟩
  have h := Fintype.card_le_of_injective w (code_iff.mp hw).1
  rw [Fintype.card_fun, Fintype.card_fin] at h
  apply le_of_pow_le_pow_left₀ hn.ne' (Nat.cast_nonneg _)
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn.ne']
  exact_mod_cast h

lemma one_rate : (1 : ℝ) ∈ rates4 P74 :=
  ⟨1, by decide, Unit, inferInstance, fun _ _ => 0, fun _ _ _ _ _ =>
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, by simp⟩

lemma one_le : 1 ≤ θ := le_csSup rates_bounded one_rate

lemma pos : 0 < θ := one_pos.trans_le one_le

lemma card_le [Fintype ι] (hw : IsCode4 P74 w) (hn : 0 < n) :
    (Fintype.card ι : ℝ) ≤ θ ^ n := by
  have h : (Fintype.card ι : ℝ) ^ (n⁻¹ : ℝ) ≤ θ :=
    le_csSup rates_bounded ⟨n, hn, ι, inferInstance, w, hw, rfl⟩
  simpa only [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn.ne'] using
    pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) h n

/-- Concatenate in disjoint intervals and use zero in the leftover coordinates. -/
lemma copies {m q : ℕ} {v : ι → Fin m → F} (hv : IsCode4 P74 v) (h : q * m ≤ n) :
    ∃ w : (Fin q → ι) → Fin n → F, IsCode4 P74 w := by
  let e : Fin q × Fin m ↪ Fin n := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb h)
  let w (x : Fin q → ι) := Function.extend e (fun t => v (x t.1) t.2) (fun _ => 0)
  have read (x) (i) (j) : w x (e (i, j)) = v (x i) j := e.injective.extend_apply _ _ _
  refine ⟨w, fun a b c d p => ?_⟩
  have u i := hv (a i) (b i) (c i) (d i) (fun j => by simpa only [read] using p (e (i, j)))
  exact ⟨funext fun i => (u i).1, funext fun i => (u i).2.1, funext fun i => (u i).2.2⟩

/-- A strict price gives a uniform exponential estimate, even for short words. -/
lemma uniform {b : ℝ} (hb : 0 < b) (lt : b < θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → F),
      IsCode4 P74 w ∧ c * b ^ n ≤ (@Fintype.card ι f : ℝ) := by
  obtain ⟨_, ⟨m, hm, ι, f, v, hv, rfl⟩, hr⟩ :=
    exists_lt_of_lt_csSup (s := rates4 P74) ⟨1, one_rate⟩ lt
  have gain := pow_lt_pow_left₀ hr hb.le hm.ne'
  rw [Real.rpow_inv_natCast_pow (by positivity) hm.ne'] at gain
  refine ⟨((max b 1) ^ m)⁻¹, by positivity, fun n => ?_⟩
  obtain ⟨w, hw⟩ := copies hv (Nat.div_mul_le_self n m)
  refine ⟨_, inferInstance, w, hw, ?_⟩
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, inv_mul_le_iff₀ (by positivity)]
  calc
    b^n = b^(n % m) * (b^m)^(n / m) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≤ _ := mul_le_mul
      ((pow_le_pow_left₀ hb.le (le_max_left _ _) _).trans
        (pow_le_pow_right₀ (le_max_right _ _) (Nat.mod_lt n hm).le))
      (pow_le_pow_left₀ (by positivity) gain.le _) (by positivity) (by positivity)

lemma sizes_bdd (n : ℕ) : BddAbove
    {k : ℕ | ∃ s : Set (Fin n → F), FourAPFree s ∧ k = s.ncard} := by
  refine ⟨Fintype.card (Fin n → F), ?_⟩
  rintro _ ⟨s, _, rfl⟩
  simpa using s.ncard_le_card

lemma attained (n : ℕ) : ∃ s : Set (Fin n → F), FourAPFree s ∧ r74 n = s.ncard := by
  apply Nat.sSup_mem _ (sizes_bdd n)
  exact ⟨_, ∅, fun _ _ h => False.elim h, rfl⟩

lemma rate_limit : Tendsto (fun n : ℕ => (r74 n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 θ) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b, hb, lt⟩ := exists_between (max_lt ha pos)
    have bpos := (le_max_right _ _).trans_lt hb
    obtain ⟨c, hc, large⟩ := uniform bpos lt
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (le_max_right a 0) bpos.le) ((div_lt_one bpos).mpr hb)
    filter_upwards [eventually_gt_atTop 0, h.eventually (gt_mem_nhds hc)] with n hn hen
    obtain ⟨ι, f, w, hw, hsize⟩ := large n
    obtain ⟨inj, free⟩ := code_iff.mp hw
    have hcard : Fintype.card ι ≤ r74 n :=
      le_csSup (sizes_bdd _) ⟨_, free, by rw [Set.ncard_range_of_injective inj,
        Nat.card_eq_fintype_card]⟩
    apply lt_of_le_of_lt (le_max_left a 0)
    apply lt_of_pow_lt_pow_left₀ n (by positivity)
    rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne']
    rw [div_pow, div_lt_iff₀ (by positivity)] at hen
    exact hen.trans_le (hsize.trans (Nat.cast_le.mpr hcard))
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨s, hs, he⟩ := attained n
    classical
    apply lt_of_le_of_lt _ ha
    rw [he, ← Set.fintypeCard_eq_ncard]
    exact le_csSup rates_bounded ⟨n, hn, s, inferInstance, Subtype.val,
      code_iff.mpr ⟨Subtype.val_injective, by rwa [Subtype.range_coe]⟩, rfl⟩

end Seven
end Shannon
