module

public import Shannon.Order

@[expose] public section

/-!
# Finite ternary relations

This file includes empty alphabets. Empty blocks can have value zero
when a translated grid misses an arc.
-/

namespace Shannon
open Finset Filter Topology

structure Graph where
  Letter : Type
  [finite : Fintype Letter]
  H : Weak Letter
  diag : ∀ x, H x x x

attribute [instance] Graph.finite
instance : CoeSort Graph Type := ⟨Graph.Letter⟩

namespace Graph

noncomputable def cap (G : Graph) := capacity G.H

def prod (G F : Graph) : Graph where
  Letter := G × F
  H x y z := G.H x.1 y.1 z.1 ∧ F.H x.2 y.2 z.2
  diag _ := ⟨G.diag _, F.diag _⟩

infixr:70 " ⊠ " => Shannon.Graph.prod

/-- A map into the parent which reflects every weak triple. -/
def Reads (G F : Graph) (f : G → F) : Prop :=
  ∀ i j k, F.H (f i) (f j) (f k) → G.H i j k

/-- Each nonconstant triple of labels has an endpoint before its middle.
Triples within a block are reflected in its alphabet. -/
def Blocks {ι : Type} (G : Graph) (B : ι → Graph) (f : ∀ i, B i → G) (r : ι → ℕ) : Prop :=
  (∀ i, Reads (B i) G (f i)) ∧
    ∀ i j k x y z, G.H (f i x) (f j y) (f k z) →
      r i < r j ∨ r k < r j ∨ (i = j ∧ j = k)

variable (G F : Graph)

lemma zero_mem : 0 ∈ rates G.H := by
  exact ⟨1, one_pos, Empty, inferInstance, Empty.elim,
    fun i => Empty.elim i, by simp⟩

lemma nonneg : 0 ≤ G.cap := le_csSup (rates_bounded G.diag) G.zero_mem

lemma pos [Nonempty G] : 0 < G.cap := zero_lt_one.trans_le (one_le_capacity G.diag)

lemma bound {x : ℝ} (hx : 0 ≤ x) (h : ∀ (n : ℕ), 0 < n →
    ∀ (ι : Type) [Fintype ι] (w : ι → Fin n → G),
      IsCode G.H w → (Fintype.card ι : ℝ) ≤ x ^ n) : G.cap ≤ x := by
  apply csSup_le ⟨_, G.zero_mem⟩
  rintro _ ⟨n, hn, ι, _, w, hw, rfl⟩
  apply le_of_pow_le_pow_left₀ hn.ne' hx
  rw [Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn.ne']
  exact h n hn ι w hw

lemma le_card : G.cap ≤ Fintype.card G := by
  apply G.bound (Nat.cast_nonneg _)
  intro n hn ι _ w h
  have hm := Fintype.card_le_of_injective _ (h.injective G.diag)
  rw [Fintype.card_fun, Fintype.card_fin] at hm
  exact_mod_cast hm

lemma read_le {G F : Graph} {f : G → F} (r : G.Reads F f) : G.cap ≤ F.cap := by
  apply G.bound F.nonneg
  intro n hn ι _ w h
  have hw : IsCode F.H (fun i j => f (w i j)) :=
    fun i j k e => h i j k fun t => r _ _ _ (e t)
  exact hw.card_le_capacity_pow F.diag hn

lemma prod_le : (G ⊠ F).cap ≤ G.cap * Fintype.card F := by
  classical
  apply bound _ (mul_nonneg G.nonneg (Nat.cast_nonneg _))
  intro n hn ι _ w h
  let l : ι → Fin n → F := fun i j => (w i j).2
  have he (s : Fin n → F) : IsCode G.H
      (fun i : {i // l i = s} => fun j => (w i.val j).1) := by
    rintro ⟨i, hi⟩ ⟨k, hk⟩ ⟨m, hm⟩ e
    have hh := h i k m fun t => ⟨e t, show F.H (l i t) (l k t) (l m t) by
      rw [hi, hk, hm]; exact F.diag _⟩
    exact ⟨Subtype.ext hh.1, Subtype.ext hh.2⟩
  calc
    _ = ∑ s : Fin n → F, (Fintype.card {i // l i = s} : ℝ) := by
      simpa using (Fintype.sum_fiberwise l (fun _ => (1 : ℝ))).symm
    _ ≤ ∑ _s : Fin n → F, G.cap ^ n :=
      sum_le_sum fun s _ => (he s).card_le_capacity_pow G.diag hn
    _ = _ := by simp [mul_pow, mul_comm]

lemma square_le : (G ⊠ G).cap ≤ G.cap ^ 2 := by
  have h : Reads (G ⊠ G) (⟨Fin 2 → G, power G.H 2, fun _ _ => G.diag _⟩ : Graph)
      (fun x => ![x.1, x.2]) := fun _ _ _ e => ⟨e 0, e 1⟩
  apply (read_le h).trans
  rcases isEmpty_or_nonempty G with hG | hG
  · apply (le_card _).trans
    change (Fintype.card (Fin 2 → G) : ℝ) ≤ _
    simpa using sq_nonneg G.cap
  exact capacity_power_le G.diag (by decide)

structure Code (G : Graph) (n : ℕ) where
  I : Type
  [fin : Fintype I]
  word : I → Fin n → G
  ok : IsCode G.H word

attribute [instance] Code.fin

noncomputable def Code.size {G : Graph} {n : ℕ} (C : Code G n) : ℝ := Fintype.card C.I

lemma codes {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ C : Code G n, c * (r * G.cap)^n ≤ C.size := by
  rcases isEmpty_or_nonempty G with hG | hG
  · have hg : G.cap = 0 := le_antisymm (by simpa using G.le_card) G.nonneg
    refine ⟨1, one_pos, ?_⟩
    rintro (_ | n)
    · exact ⟨⟨Unit, fun _ => Fin.elim0, fun _ _ _ _ => ⟨rfl, rfl⟩⟩, by simp [Code.size]⟩
    · exact ⟨⟨Empty, Empty.elim, fun i => Empty.elim i⟩, by simp [Code.size, hg]⟩
  let b := r * G.cap
  have bp : 0 < b := mul_pos hr G.pos
  have unit (n) : ∃ C : Code G n, C.size = 1 :=
    ⟨⟨Unit, fun _ _ => Classical.arbitrary G, fun _ _ _ _ => ⟨rfl, rfl⟩⟩,
      by simp [Code.size]⟩
  by_cases hb : b ≤ 1
  · refine ⟨1, one_pos, fun n => ?_⟩
    obtain ⟨C, hC⟩ := unit n
    exact ⟨C, by rw [hC, one_mul]; exact pow_le_one₀ bp.le hb⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    (eventually_large_codes (le_of_not_ge hb) (mul_lt_of_lt_one_left G.pos hr'))
  refine ⟨(b ^ k)⁻¹, by positivity, fun n => ?_⟩
  rcases le_total k n with h | h
  · obtain ⟨ι, f, w, hw, hs⟩ := hk n h
    exact ⟨⟨ι, w, hw⟩, (mul_le_of_le_one_left (pow_pos bp _).le
      (inv_le_one_of_one_le₀ (one_le_pow₀ (le_of_not_ge hb)))).trans hs.le⟩
  obtain ⟨C, hC⟩ := unit n
  exact ⟨C, by rw [hC, inv_mul_le_iff₀ (by positivity), mul_one]
               exact pow_le_pow_right₀ (le_of_not_ge hb) h⟩

variable {G}

lemma remove_factor {x y c : ℝ} (hy : 0 ≤ y) (hc : 0 < c)
    (h : ∀ n : ℕ, 0 < n → c * x ^ n ≤ y ^ n) : x ≤ y := by
  by_contra! hxy
  have hy' : 0 < y := by simpa using (mul_pos hc (pow_pos (hy.trans_lt hxy) 1)).trans_le (h 1 one_pos)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max 1 (1 / c)) ((one_lt_div hy').mpr hxy)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hn
  have hp : 0 < n := by by_contra! h'; simp [Nat.eq_zero_of_le_zero h'] at h₁
  rw [div_pow, div_lt_div_iff₀ hc (by positivity), one_mul, mul_comm _ c] at h₂
  exact h₂.not_ge (h n hp)

lemma le_prod (G F : Graph) : G.cap * F.cap ≤ (G ⊠ F).cap := by
  have ht : Tendsto (fun r => r * G.cap * (r * F.cap)) (𝓝[<] (1 : ℝ)) (𝓝 (G.cap * F.cap)) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (a := (1 : ℝ)) (s := Set.Iio (1 : ℝ))
      ((tendsto_id.mul_const G.cap).mul (tendsto_id.mul_const F.cap))
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  obtain ⟨c, hc, cs⟩ := G.codes hr.1 hr.2
  obtain ⟨d, hd, ds⟩ := F.codes hr.1 hr.2
  apply remove_factor (G ⊠ F).nonneg (mul_pos hc hd)
  intro n hn
  obtain ⟨C, hC⟩ := cs n
  obtain ⟨D, hD⟩ := ds n
  have hw : IsCode (G ⊠ F).H
      (fun i : C.I × D.I => fun t => (C.word i.1 t, D.word i.2 t)) := by
    intro i j k e
    have a := C.ok i.1 j.1 k.1 fun t => (e t).1
    have b := D.ok i.2 j.2 k.2 fun t => (e t).2
    exact ⟨Prod.ext a.1 b.1, Prod.ext a.2 b.2⟩
  rw [mul_pow, mul_mul_mul_comm]
  refine (mul_le_mul hC hD (mul_nonneg hd.le (pow_nonneg (mul_nonneg hr.1.le F.nonneg) _))
    (Nat.cast_nonneg _)).trans ?_
  simpa only [cap, Code.size, Fintype.card_prod, Nat.cast_mul] using
    hw.card_le_capacity_pow (G ⊠ F).diag hn

end Shannon.Graph

