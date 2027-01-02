module

public import F5Lines.Capacity
public import Mathlib.Data.Set.Card

/-!
# Codes and ordinary line-free sets

Repeat one finite code and pad unused coordinates by zero. Any strict
capacity bound then holds in every sufficiently large dimension.
-/

@[expose] public section
noncomputable section
namespace Shannon
open Filter Topology

variable {n : ℕ}

/-- A subset of the vector space containing no full affine line. -/
def LineFree (s : Set (Fin n → ZMod 5)) : Prop :=
  ∀ x d : Fin n → ZMod 5, (∀ t : ZMod 5, x + t • d ∈ s) → d = 0

/-- Maximum cardinality of a line-free set in dimension n. -/
def lineFreeNumber (n : ℕ) : ℕ :=
  sSup {k | ∃ s : Set (Fin n → ZMod 5), LineFree s ∧ s.ncard = k}

namespace Lines

theorem free_code {s : Set (Fin n → F)} (h : LineFree s) :
    IsCode P55 (Subtype.val : s → Fin n → F) := by
  intro i e
  unfold P55 at e
  choose x d hd using e
  have hw (j : Fin 5) : (i j).val = x + (j.val : F) • d :=
    funext fun c => hd c j
  have he : d = 0 := by
    apply h x
    intro t
    have hv := hw ⟨t.val, ZMod.val_lt t⟩
    rw [show ((⟨t.val, ZMod.val_lt t⟩ : Fin 5).val : F) = t from ZMod.natCast_zmod_val t] at hv
    exact hv ▸ (i _).property
  intro t u
  exact Subtype.ext (by simp [hw, he])

theorem code_free {ι : Type} {w : ι → Fin n → F} (hw : IsCode P55 w) :
    LineFree (Set.range w) := by
  intro x d h
  choose i hi using h
  have e := hw (fun t => i t.val) (fun c => ⟨x c, d c, fun t => congrFun (hi _) c⟩) 1 0
  simpa [hi] using congrArg w e

theorem bounded (n : ℕ) :
    BddAbove {k | ∃ s : Set (Fin n → F), LineFree s ∧ s.ncard = k} := by
  refine ⟨Nat.card (Fin n → F), ?_⟩
  rintro _ ⟨s, _, rfl⟩
  exact Set.ncard_le_card _

theorem best (n : ℕ) : ∃ s : Set (Fin n → F), LineFree s ∧ s.ncard = lineFreeNumber n := by
  refine Nat.sSup_mem ?_ (bounded n)
  exact ⟨_, ∅, fun _ _ h => False.elim (h 0), rfl⟩

variable {b : ℝ}

theorem large (hb : 1 ≤ b) (h : b < capacity P55) :
    ∀ᶠ n in atTop, ∃ s : Set (Fin n → F), LineFree s ∧ b^n < s.ncard := by
  obtain ⟨_, ⟨m, hm, ι, fi, w, hw, rfl⟩, hr⟩ :=
    exists_lt_of_lt_csSup (s := rates P55) ⟨1, rate_one P55⟩ h
  have hp := zero_lt_one.trans_le hb
  have hc := pow_lt_pow_left₀ hr hp.le hm.ne'
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hm.ne'] at hc
  have hg := (one_lt_div (pow_pos hp m)).mpr hc
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b^m) hg
  filter_upwards [eventually_ge_atTop (k*m)] with n hn
  let e : Fin (n/m) × Fin m ↪ Fin n :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.div_mul_le_self n m))
  let v (x : Fin (n/m) → ι) := Function.extend e (fun j => w (x j.1) j.2) (fun _ => 0)
  have read (x j l) : v x (e (j, l)) = w (x j) l := e.injective.extend_apply _ _ _
  have hv : IsCode P55 v := by
    intro i hi t u
    funext j
    exact hw (fun t => i t j) (fun l => by simpa only [read] using hi (e (j, l))) t u
  refine ⟨Set.range v, code_free hv, ?_⟩
  have inj : Function.Injective v := Box.Indep.injective (G := lines.power n) hv
  rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow]
  have ht := hk.trans_le (pow_le_pow_right₀ hg.le ((Nat.le_div_iff_mul_le hm).mpr hn))
  rw [div_pow, lt_div_iff₀ (by positivity)] at ht
  apply lt_of_le_of_lt (pow_le_pow_right₀ hb (Nat.lt_mul_div_succ n hm).le)
  rwa [pow_mul, pow_succ']

theorem growth (hc : 1 < capacity P55) :
    Tendsto (fun n => (lineFreeNumber n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (capacity P55)) := by
  classical
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop 0, large (le_max_left 1 a) (max_lt hc ha)] with n hn h
    obtain ⟨s, hs, hb⟩ := h
    apply (le_max_right 1 a).trans_lt
    apply lt_of_pow_lt_pow_left₀ n (by positivity)
    rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne']
    exact hb.trans_le (Nat.cast_le.mpr (le_csSup (bounded n) ⟨s, hs, rfl⟩))
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨s, hs, he⟩ := best n
    apply lt_of_le_of_lt _ ha
    refine le_csSup (rates_bdd pdiag) ⟨n, hn, s, inferInstance, _, free_code hs, ?_⟩
    rw [Set.fintypeCard_eq_ncard, he]

end Lines
end Shannon
