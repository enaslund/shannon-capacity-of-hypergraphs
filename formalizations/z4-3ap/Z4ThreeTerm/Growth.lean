module

public import Z4ThreeTerm.Definitions
import Mathlib.Analysis.Subadditive

/-!
# Existence of the growth rate

Concatenating two families multiplies their sizes. Apply the subadditive
sequence lemma to the negative logarithm of the maximum size.
-/

public section

namespace Z4ThreeTerm
open Finset Filter Topology

variable {m n : ℕ}

/-- Separation of endpoint indices also guarantees an injective encoding. -/
theorem exists_free {α : Type} [Fintype α] (f : α → Fin n → ZMod 4)
    (h : ∀ x y z, f x + f z = f y + f y → x = z) :
    ∃ s : Finset (Fin n → ZMod 4), Free s ∧ s.card = Fintype.card α := by
  refine ⟨univ.image f, ?_, ?_⟩
  · intro x hx y hy z hz he
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    obtain ⟨c, _, rfl⟩ := mem_image.mp hz
    exact congrArg f (h a b c he)
  · have hinj : Function.Injective f := fun x y e => h x x y (by rw [e])
    rw [card_image_of_injective _ hinj, card_univ]

private theorem sizes_bdd (n : ℕ) :
    BddAbove {k | ∃ s : Finset (Fin n → ZMod 4), Free s ∧ s.card = k} := by
  refine ⟨Fintype.card (Fin n → ZMod 4), ?_⟩
  rintro k ⟨s, _, rfl⟩
  exact card_le_univ s

theorem Free.card_le {s : Finset (Fin n → ZMod 4)} (hs : Free s) : s.card ≤ r n :=
  le_csSup (sizes_bdd n) ⟨s, hs, rfl⟩

theorem attained (n : ℕ) : ∃ s : Finset (Fin n → ZMod 4), Free s ∧ s.card = r n :=
  Nat.sSup_mem (by exact ⟨0, ∅, by simp [Free], rfl⟩) (sizes_bdd n)

theorem r_pos (n : ℕ) : 0 < (r n : ℝ) := by
  have h : Free ({0} : Finset (Fin n → ZMod 4)) := by simp [Free]
  exact Nat.cast_pos.mpr (Nat.succ_le_iff.mp (by simpa using h.card_le))

/-- A progression in a product with distinct endpoints has distinct
endpoints in at least one factor. -/
theorem supermultiplicative (m n : ℕ) : r m * r n ≤ r (m + n) := by
  obtain ⟨s, hs, es⟩ := attained m
  obtain ⟨t, ht, et⟩ := attained n
  let f (p : s × t) := Fin.append p.1.val p.2.val
  have sep (x y z : s × t) (h : f x + f z = f y + f y) : x = z := by
    apply Prod.ext
    · apply Subtype.ext
      apply hs _ x.1.property _ y.1.property _ z.1.property
      funext i
      simpa [f] using congrFun h (Fin.castAdd n i)
    · apply Subtype.ext
      apply ht _ x.2.property _ y.2.property _ z.2.property
      funext i
      simpa [f] using congrFun h (Fin.natAdd m i)
  obtain ⟨u, hu, eu⟩ := exists_free f sep
  simpa [eu, es, et] using hu.card_le

theorem rate_le (hn : 0 < n) : (r n : ℝ) ^ (n⁻¹ : ℝ) ≤ T := by
  refine le_csSup ?_ ⟨n, hn, rfl⟩
  refine ⟨4, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  apply le_of_pow_le_pow_left₀ hk.ne' (by norm_num)
  rw [Real.rpow_inv_natCast_pow (r_pos k).le hk.ne']
  obtain ⟨s, _, hs⟩ := attained k
  have h : r k ≤ 4 ^ k := by
    simpa [hs, Fintype.card_fun, ZMod.card] using card_le_univ s
  exact_mod_cast h

theorem T_pos : 0 < T :=
  (Real.rpow_pos_of_pos (r_pos 1) _).trans_le (rate_le one_pos)

theorem size_le_pow (hn : 0 < n) : (r n : ℝ) ≤ T ^ n := by
  have h := pow_le_pow_left₀ (by positivity) (rate_le hn) n
  rwa [Real.rpow_inv_natCast_pow (r_pos n).le hn.ne'] at h

theorem growth_limit :
    Tendsto (fun n : ℕ => (r n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 T) := by
  have sub : Subadditive (fun n => -Real.log (r n)) := by
    intro m n
    rw [← neg_add, neg_le_neg_iff, ← Real.log_mul (r_pos m).ne' (r_pos n).ne']
    exact Real.log_le_log (mul_pos (r_pos m) (r_pos n)) (by exact_mod_cast supermultiplicative m n)
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · unfold T at hx
    obtain ⟨_, ⟨k, hk, rfl⟩, h⟩ := exists_lt_of_lt_csSup (by exact ⟨_, 1, one_pos, rfl⟩) hx
    by_cases hp : 0 < x
    · have iff (i : ℕ) : x < (r i : ℝ) ^ (i⁻¹ : ℝ) ↔ -Real.log (r i) / i < -Real.log x := by
        rw [neg_div, neg_lt_neg_iff, div_eq_mul_inv, Real.log_lt_iff_lt_exp hp,
          Real.rpow_def_of_pos (r_pos i)]
      exact (sub.eventually_div_lt_of_div_lt hk.ne' ((iff k).mp h)).mono fun i hi => (iff i).mpr hi
    exact Eventually.of_forall fun i => (not_lt.mp hp).trans_lt (Real.rpow_pos_of_pos (r_pos i) _)
  · exact (eventually_gt_atTop 0).mono fun _ hn => (rate_le hn).trans_lt hx

end Z4ThreeTerm
