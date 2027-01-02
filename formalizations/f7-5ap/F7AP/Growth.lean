module

public import F7AP.Progressions

/-!
# Capacity as the ordinary limit of extremal sizes

A code on a pulled-back alphabet gives an actual set of words in
the field, and every such set in the image alphabet gives a code.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five
open Filter Topology
variable {α : Type} {n : ℕ}

theorem Model.large (X : Model α) {b : ℝ} (hb : 0 < b) (h : b < X.val) :
    ∀ᶠ n : ℕ in atTop, ∃ C : Code X n, b^n < C.size := by
  obtain ⟨r, h₁, h₂⟩ := exists_between h
  have hr := hb.trans h₁
  obtain ⟨c, hc, g⟩ := X.approximate hr h₂
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb.le hr.le)
    ((div_lt_one hr).mpr h₁)
  filter_upwards [lim.eventually (gt_mem_nhds hc)] with n hn
  obtain ⟨C, hC⟩ := g n
  rw [div_pow, div_lt_iff₀ (by positivity)] at hn
  exact ⟨C, hn.trans_le hC⟩

def sizes (A : Set K) (n : ℕ) : Set ℕ :=
  {k | ∃ s : Set (Fin n → K), FiveAPFree s ∧ (∀ a ∈ s, ∀ i, a i ∈ A) ∧ k = s.ncard}

theorem bounded (A : Set K) (n : ℕ) : BddAbove (sizes A n) := by
  refine ⟨Nat.card (Fin n → K), ?_⟩
  rintro _ ⟨s, _, _, rfl⟩
  exact s.ncard_le_card

theorem attained (A : Set K) (n : ℕ) : r75 A n ∈ sizes A n := by
  apply Nat.sSup_mem _ (bounded A n)
  exact ⟨_, ∅, fun _ _ h => (h 0).elim, fun _ h => h.elim, rfl⟩

theorem realize (f : α → K) (C : Code ((space K).pull f) n) :
    Fintype.card C.Idx ∈ sizes (Set.range f) n := by
  let D : Code (space K) n := ⟨C.Idx, fun a j => f (C.word a j), C.valid⟩
  refine ⟨Set.range D.word, ?_, ?_, ?_⟩
  · intro a d h
    choose t ht using h
    have he (j) : AP (fun i => D.word (t i) j) := by
      refine ⟨d j, fun i => ?_⟩
      simp [ht, slot]
    have hw := congrArg D.word (D.valid t he 1)
    simpa [ht] using hw
  · rintro _ ⟨a, rfl⟩ j
    exact ⟨C.word a j, rfl⟩
  · rw [Set.ncard_range_of_injective D.injective, Nat.card_eq_fintype_card]

theorem encode (f : α → K) {m : ℕ} (h : m ∈ sizes (Set.range f) n) :
    ∃ C : Code ((space K).pull f) n, C.size = m := by
  classical
  obtain ⟨s, hs, hr, rfl⟩ := h
  choose w hw using (show ∀ a : s, ∀ j, ∃ z, f z = a.val j from
    fun a j => hr _ a.property j)
  have valid : IsCode ((space K).pull f).edge w := by
    intro t he i
    have hp : AP (fun r => (t r).val) := by
      apply AP.pi
      intro j
      have hx : AP (fun r => f (w (t r) j)) := he j
      simpa only [hw] using hx
    obtain ⟨d, hd⟩ := hp
    have hz := hs (t 0).val d (fun r => by
      change (t 0).val + slot r • d ∈ s
      rw [← show (t r).val = _ from hd r]
      exact (t r).property)
    exact Subtype.ext (by simpa [hz] using hd i)
  refine ⟨⟨s, w, valid⟩, ?_⟩
  exact congrArg Nat.cast (Set.fintypeCard_eq_ncard s)

theorem growth [Fintype α] (f : α → K) (hp : 0 < ((space K).pull f).val) :
    Tendsto (fun n : ℕ => (r75 (Set.range f) n : ℝ) ^ (n⁻¹ : ℝ))
      atTop (𝓝 ((space K).pull f).val) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨r, hr, h⟩ := exists_between (max_lt hb hp)
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hr
    filter_upwards [eventually_gt_atTop 0, Model.large _ h₂ h] with n hn he
    obtain ⟨C, hC⟩ := he
    apply h₁.trans
    apply lt_of_pow_lt_pow_left₀ n (by positivity)
    rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne']
    exact hC.trans_le (Nat.cast_le.mpr (le_csSup (bounded _ _) (realize f C)))
  · intro b hb
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨C, hC⟩ := encode f (attained (Set.range f) n)
    apply lt_of_pow_lt_pow_left₀ n (hp.trans hb).le
    rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne', ← hC]
    exact (C.size_le hn).trans_lt (pow_lt_pow_left₀ hb hp.le hn.ne')

end Shannon.Five
