module

public import Petals.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Finite codes and exponential estimates -/

@[expose] public section
noncomputable section
namespace Shannon.Petals
open Finset Filter Real

variable {n k : ℕ} {A : Finset (Word n)}

theorem frac_code (h : FractionalCode k A) : SFCode k A := by
  intro x hx hw i l
  apply h univ x (fun _ => 1) (fun j _ => hx j) (fun _ _ => one_pos) (by simp)
    _ i (mem_univ _) l (mem_univ _)
  intro j
  rcases hw j with e | e | ⟨a,e⟩
  · exact .inl fun b _ => e b
  · right
    simp [e]
  · right
    simp [e]

theorem frac_singleton (k : ℕ) (x : Word n) : FractionalCode k {x} := by
  intro ι s w μ hf _ _ _ i hi l hl
  exact (mem_singleton.mp (hf i hi)).trans (mem_singleton.mp (hf l hl)).symm

@[simp] lemma weight_unit (A : Finset (Word n)) : binaryWeight 1 1 A = A.card := by
  simp [binaryWeight]

lemma card_rate_le (hn : 0 < n) (A : Finset (Word n)) :
    (A.card : ℝ) ^ (n⁻¹ : ℝ) ≤ 2 := by
  have h : (A.card : ℝ) ≤ (2 : ℝ)^n := by
    exact_mod_cast (show A.card ≤ 2^n by simpa [Word, Fintype.card_fun] using card_le_univ A)
  exact (rpow_le_rpow (Nat.cast_nonneg _) h (by positivity)).trans_eq
    (pow_rpow_inv_natCast (by norm_num) hn.ne')

lemma theta_le_two (k : ℕ) : thetaSF k ≤ 2 := by
  apply csSup_le
  · exact ⟨_, 1, by decide, _, frac_code (frac_singleton k fun _ => true), rfl⟩
  · rintro _ ⟨n, hn, A, _, rfl⟩
    exact card_rate_le hn A

lemma frac_rate (hn : 0 < n) (h : FractionalCode k A) :
    (A.card : ℝ) ^ (n⁻¹ : ℝ) ≤ fracSF k 1 1 := by
  apply le_csSup
  · refine ⟨2, ?_⟩
    rintro _ ⟨m, hm, B, _, rfl⟩
    rw [weight_unit]
    exact card_rate_le hm B
  · exact ⟨n, hn, A, h, by rw [weight_unit]⟩

lemma one_le_frac (k : ℕ) : 1 ≤ fracSF k 1 1 := by
  simpa using frac_rate (n := 1) (by decide) (frac_singleton k fun _ => true)

lemma frac_le_theta (k : ℕ) : fracSF k 1 1 ≤ thetaSF k := by
  apply csSup_le
  · exact ⟨_, 1, by decide, _, frac_singleton k (fun _ => true), rfl⟩
  rintro _ ⟨n, hn, A, hc, rfl⟩
  rw [weight_unit]
  apply le_csSup
  · refine ⟨2, ?_⟩
    rintro _ ⟨m, hm, B, _, rfl⟩
    exact card_rate_le hm B
  · exact ⟨n, hn, A, frac_code hc, rfl⟩

lemma theta_pos (k : ℕ) : 0 < thetaSF k :=
  one_pos.trans_le ((one_le_frac k).trans (frac_le_theta k))

theorem card_le_pow (hn : 0 < n) (h : SFCode k A) :
    (A.card : ℝ) ≤ thetaSF k ^ n := by
  have hr : (A.card : ℝ) ^ (n⁻¹ : ℝ) ≤ thetaSF k := by
    apply le_csSup
    · refine ⟨2, ?_⟩
      rintro _ ⟨m, hm, B, _, rfl⟩
      exact card_rate_le hm B
    · exact ⟨n, hn, A, h, rfl⟩
  simpa [rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) A.card) hn.ne'] using
    pow_le_pow_left₀ (by positivity) hr n

theorem frac_card_le_pow (hn : 0 < n) (h : FractionalCode k A) :
    (A.card : ℝ) ≤ fracSF k 1 1 ^ n := by
  simpa [rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) A.card) hn.ne'] using
    pow_le_pow_left₀ (by positivity) (frac_rate hn h) n

/-- A fixed multiplicative loss has no effect on the exponential rate. -/
theorem exponential_le {a b C : ℝ} (hb : 0 ≤ b) (hC : 0 < C)
    (h : ∀ n : ℕ, 0 < n → a^n ≤ C * b^n) : a ≤ b := by
  by_contra! hlt
  have ha := hb.trans_lt hlt
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb ha.le)
    ((div_lt_one ha).mpr hlt)
  obtain ⟨n, hn, hp⟩ := ((t.eventually (gt_mem_nhds (one_div_pos.mpr hC))).and
    (eventually_gt_atTop 0)).exists
  change (b / a) ^ n < 1 / C at hn
  rw [div_pow, div_lt_div_iff₀ (by positivity) hC] at hn
  linarith [h n hp]

/-- Change the coordinate type without changing the length. -/
theorem index_bound {ι α : Type} [Fintype ι] [Fintype α] (hn : 0 < Fintype.card α)
    (hk : 2 ≤ k) (w : ι → α → Bool)
    (h : ∀ x : Fin k → ι, (∀ j, SF k fun i => w (x i) j) → ∀ i l, x i = x l) :
    (Fintype.card ι : ℝ) ≤ thetaSF k ^ Fintype.card α := by
  classical
  let e := (Fintype.equivFin α).symm
  let f (i : ι) : Word (Fintype.card α) := w i ∘ e
  have inj : Function.Injective f := by
    intro a b hab
    have eq : w a = w b := funext fun j => by
      simpa [f] using congrFun hab (e.symm j)
    let p : Fin k := ⟨0, by omega⟩
    let q : Fin k := ⟨1, by omega⟩
    have hqp : q ≠ p := by simp [q,p]
    have hh := h (fun i => if i = p then a else b) (by
      intro j
      have e' (i : Fin k) : w (if i = p then a else b) j = w b j := by split <;> simp [eq]
      cases hj : w b j
      · exact .inr (.inl (fun i => (e' i).trans hj))
      · exact .inl (fun i => (e' i).trans hj)) p q
    simpa [hqp] using hh
  have hc : SFCode k (univ.image f) := by
    intro x hx hw i l
    choose y hy using fun i => (mem_image.mp (hx i)).imp fun j hj => hj.2
    have hg : ∀ j, SF k fun i => w (y i) j := by
      intro j
      have hj := hw (e.symm j)
      simp_rw [← hy] at hj
      simpa [f] using hj
    rw [← hy, ← hy, h y hg i l]
  simpa [card_image_of_injective _ inj] using card_le_pow hn hc

end Shannon.Petals
