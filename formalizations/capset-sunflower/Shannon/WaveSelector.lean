module

public import Shannon.ShortArms

@[expose] public section

/-!
# A second row in the upper-space test

Use all flags active on the first row as one signed arm. The other arm
is the usual high and low pair. The center has first row zero on the
upper space and second row active only on the extension.
-/

noncomputable section
namespace Shannon.Layer.Active.Wave
open Tensor Target Flags
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E]

def either (ab : Form E × Form E) (U : Space E) : Prop :=
  ¬ (¬ hit ab.1 U ∧ ¬ hit ab.2 U)

private def extra (a b : Form E) (X : Flag E) : Prop :=
  ¬ hit a X.2 ∧ ¬ hit b X.1 ∧ hit b X.2

private def group (a b : Form E) (χ : Space E → Prop) (i : Fin 3) (X : Flag E) : Prop :=
  ![extra a b, active a, Arm a b χ] i X

variable {a b : Form E} {χ : Space E → Prop} {X Y Z : Flag E}

private lemma extra.core (h : extra a b X) (hs : X.1 ≤ X.2) : Core a b X := by
  refine ⟨fun ha => h.1 (ha.mono hs), h.2.1, fun he => ?_⟩
  apply h.2.2
  intro v hv
  have : a v + b v = 0 := he hv
  rwa [show a v = 0 from miss h.1 hv, zero_add] at this

private lemma agree (e : Edge X Y Z) (h : ¬hit a X.2) : active a Y ↔ active a Z := by
  rcases e with ⟨T, x, y, z, t, rfl, rfl, rfl⟩ | ⟨T, x, y, z, rfl, rfl, rfl⟩
  · have ht : ¬hit a T := fun u => h (u.mono (le_adjoin _ _))
    have r := congrArg a t
    rw [map_add, map_add, show a x = 0 from miss h (here T x), zero_add, map_zero] at r
    have eq : a y = a z := add_right_cancel (r.trans (double _).symm)
    exact (hit_adjoin ht).trans (by rw [eq]; exact (hit_adjoin ht).symm)
  · have hx : ¬hit a (adjoin T x) := fun u => h (u.mono (le_adjoin _ _))
    have hy : ¬hit a (adjoin T y) :=
      fun u => h (u.mono (adjoin_le ((le_adjoin _ _).trans (le_adjoin _ _)) (here _ _)))
    have ht : ¬hit a T := fun u => hx (u.mono (le_adjoin _ _))
    refine (hit_adjoin hy).trans ((hit_adjoin ht).symm.trans ?_)
    exact ⟨fun hz => hz.mono (le_adjoin _ _), fun hz hn =>
      hz (adjoin_le hn (miss hx (here _ _)))⟩

private lemma before (e : Edge X Y Z) (h : extra a b X) (p : High a b Z) : False := by
  rcases e with ⟨T, x, y, z, t, rfl, rfl, rfl⟩ | ⟨T, x, y, z, rfl, rfl, rfl⟩
  · exact h.1 (p.1.mono (le_adjoin _ _))
  · have ht : ¬hit a T := fun u => h.1 (u.mono ((le_adjoin _ _).trans (le_adjoin _ _)))
    have hx : a x = 0 := miss h.1 (le_adjoin _ _ (here _ _))
    have eq : (pair T z x).2 ⊓ a.ker = adjoin T x := by
      change adjoin (adjoin T z) x ⊓ a.ker = _
      rw [cut_zero _ _ _ hx, cut_one ht ((hit_adjoin ht).mp p.1)]
    exact h.2.1 (show hit b (adjoin T x) from eq ▸ p.2)

private lemma remaining {i : Fin 3} (h : group a b χ i X)
    (hs : X.1 ≤ X.2) (hn : ¬ active a X) : hit (a + b) X.2 := by
  fin_cases i
  · exact (extra.core h hs).2.2
  · exact (hn h).elim
  · exact Arm.active h hs

private lemma through {i j : Fin 3} (e : Edge X Y Z) (h : extra a b X)
    (sx : X.1 ≤ X.2) (sy : Y.1 ≤ Y.2) (sz : Z.1 ≤ Z.2)
    (g : group a b χ i Y) (f : group a b χ j Z) : i = j ∧ i ≠ 0 := by
  have eq := agree e h.1
  by_cases hy : active a Y
  · have hz := eq.mp hy
    have hi : i = 1 := by
      fin_cases i
      · exact ((show extra a b Y from g).1 hy).elim
      · rfl
      · rcases (show Arm a b χ Y from g) with p | p
        · exact (h.1 (p.1.mono e.next)).elim
        · exact (p.1 hy).elim
    have hj : j = 1 := by
      fin_cases j
      · exact ((show extra a b Z from f).1 hz).elim
      · rfl
      · rcases (show Arm a b χ Z from f) with p | p
        · exact (before e h p).elim
        · exact (p.1 hz).elim
    simp [hi, hj]
  have hz := mt eq.mpr hy
  have hi : i = 2 := by
    fin_cases i
    · exact (incompatible e.rotate (extra.core g sy) (remaining f sz hz) (h.core sx)).elim
    · exact (hy g).elim
    · rfl
  have hj : j = 2 := by
    fin_cases j
    · exact (incompatible e (h.core sx) (remaining g sy hy) (extra.core f sz)).elim
    · exact (hz f).elim
    · rfl
  simp [hi, hj]

private lemma project {i j k : Fin 3} (e : Edge X Y Z)
    (sx : X.1 ≤ X.2) (sy : Y.1 ≤ Y.2) (sz : Z.1 ≤ Z.2)
    (hx : group a b χ i X) (hy : group a b χ j Y) (hz : group a b χ k Z) :
    Ak 2 i j k := by
  have t : ∀ i j k : Fin 3, (i = 0 → j = k ∧ j ≠ 0) → (j = 0 → k = i ∧ k ≠ 0) →
      (k = 0 → i = j ∧ i ≠ 0) → Ak 2 i j k := by unfold Ak; decide
  apply t
  · rintro rfl; exact through e hx sx sy sz hy hz
  · rintro rfl; exact through e.rotate hy sy sz sx hz hx
  · rintro rfl; exact through e.rotate.rotate hz sz sx sy hx hy

private lemma diagonal {i j k : Fin 3} (hs : X.1 ≤ X.2)
    (hx : group a b χ i X) (hy : group a b χ j X) (hz : group a b χ k X) :
    Ak 2 i j k := by
  have zero {l : Fin 3} (h : extra a b X) (g : group a b χ l X) : l = 0 := by
    fin_cases l
    · rfl
    · exact (h.1 g).elim
    · exact ((h.core hs).noArm (χ := χ) g).elim
  by_cases hi : i = 0
  · subst i
    exact .inl ⟨(zero hx hy).symm, (zero hx hy).trans (zero hx hz).symm⟩
  exact .inr (.inl ⟨hi, fun e => hi (zero (show group a b χ 0 X from e ▸ hy) hx),
    fun e => hi (zero (show group a b χ 0 X from e ▸ hz) hx)⟩)

variable [Finite E] {β γ : Type} {T : Graph} {G : Model β} {L : β → Flag E} {s : Finset β}
  {w : β → ℝ} {d : ℕ}

private def inputs (V : Global T) (G : Model β) (w : β → ℝ) (L : β → Flag E)
    (s : Finset β) (a b : Form E) (χ : Space E → Prop) : Fin 3 → ℝ :=
  ![∑ i ∈ keep L s (extra a b), w i, cost V G w (keep L s (active a)),
    armPrice V G w L s a b χ]

private lemma value (V : Global T) (a b : Form E) (χ : Space E → Prop)
    (h : System d G L s) (hw : ∀ i, 0 ≤ w i) :
    signed.price V (inputs V G w L s a b χ) ≤
      cost V G w (keep L s fun X => either (a, b) X.2) := by
  apply quotient V G w signed _ (fun i => keep L s (group a b χ i)) _ hw
  · intro i j hj
    obtain ⟨hj₀, p⟩ := kept.mp hj
    refine kept.mpr ⟨hj₀, fun u => ?_⟩
    fin_cases i
    · exact u.2 (show extra a b _ from p).2.2
    · exact u.1 p
    · exact add_miss u.1 u.2 (Arm.active p (h.dims hj₀).1)
  · intro r t u i j k hi hj hk e
    obtain ⟨i', a'⟩ := kept.mp hi
    obtain ⟨j', b'⟩ := kept.mp hj
    obtain ⟨k', c'⟩ := kept.mp hk
    rcases h.edges i' j' k' e with ⟨rfl, rfl⟩ | g | g
    · exact diagonal (h.dims k').1 a' b' c'
    · exact project g (h.dims i').1 (h.dims j').1 (h.dims k').1 a' b' c'
    · have swap : ∀ i j k : Fin 3, Ak 2 i k j → Ak 2 i j k := by unfold Ak; decide
      exact swap _ _ _ (project g (h.dims i').1 (h.dims k').1 (h.dims j').1 a' c' b')
  · intro i
    fin_cases i
    · apply (h.sub (subset _ _ _)).free V hw
      intro i j k hi hj hk e
      have q {l} (hl : l ∈ keep L s (group a b χ 0)) :=
        extra.core (kept.mp hl).2 (h.dims (kept.mp hl).1).1
      exact incompatible e (q hi) (q hj).2.2 (q hk)
    · exact le_rfl
    · exact armValue V a b χ h hw

lemma marginal (E : Type) [AddCommGroup E] [Module F E] [Finite E] (d : ℕ) :
    Marginal (E := E) d either (1 - (1 / 2 ^ (d + 1)) ^ 2) := by
  intro U hu
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp_rw [either, ind_not, ind_and, Finset.expect_sub_distrib, Fintype.expect_const]
  rw [← Fintype.expect_mul_expect, prob_miss hu, pow_two]

variable [Fintype γ] [Nonempty γ] {σ : γ → Space E → Prop} {v g r : ℝ}

theorem selected {V : Global cap} {o : Option ℕ} (hg : ScopedValue (E := E) o V d hit g)
    (hv : ScopedValue o V d σ v) (hr : ScopedValue (E := E) o V (d + 1) hit r) :
    let x : ℝ := 1 / 2 ^ (d + 1)
    ScopedValue (E := E) o V (d + 1) either (A V (x ^ 2 / 4) r ((1 - x) * (g + x * v / 2))) := by
  intro x β G L s w h p hw
  unfold LocalValue
  let m := ∑ i ∈ s, w i
  let t := (1 - x) * (g + x * v / 2)
  let W (a b : Form E) (c : γ) := inputs V G w L s a b (σ c)
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ => hw i
  have zero (a b : Form E) (c : γ) (i : Fin 3) : 0 ≤ W a b c i := by
    fin_cases i
    · exact Finset.sum_nonneg fun j _ => hw j
    · exact cost_nonneg _ _ _ _
    · exact add_nonneg (cost_nonneg _ _ _ _) (cost_nonneg _ _ _ _)
  have estimates (i : Fin 3) : m * ![x ^ 2 / 4, r, t] i ≤ 𝔼 a, 𝔼 b, 𝔼 c, W a b c i := by
    fin_cases i
    · change m * (x ^ 2 / 4) ≤ 𝔼 a, 𝔼 b, 𝔼 _c : γ, ∑ i ∈ keep L s (extra a b), w i
      rw [mul_comm]
      refine (mass_three w L s (fun a b (_ : γ) => extra a b) ?_).ge
      intro i hi
      simp_rw [Fintype.expect_const]
      have e (a b : Form E) : ind (extra a b (L i)) =
          ind (¬hit a (L i).2) * (ind (¬hit b (L i).1) - ind (¬hit b (L i).2)) := by
        by_cases hb : hit b (L i).1
        · simp [extra, ind, hb, hb.mono (h.dims hi).1]
        by_cases hu : hit b (L i).2 <;> simp [extra, ind, hb, hu]
      simp_rw [e]
      rw [← Fintype.expect_mul_expect, Finset.expect_sub_distrib, prob_miss (h.dims hi).2.1,
        prob_miss (h.dims hi).2.2, pow_succ _ (d + 1)]
      unfold x
      ring
    · change m * r ≤ 𝔼 a, 𝔼 _b : Form E, 𝔼 _c : γ, cost V G w (keep L s (active a))
      simp_rw [Fintype.expect_const]
      rw [mul_comm]
      exact hr h p hw
    · exact hg.arm hv.low h p hw
  have bound := three_means V signed W zero (v := fun i => m * ![x ^ 2 / 4, r, t] i) estimates
  rw [signed.scale V _ hm] at bound
  rw [mul_comm, ← Finset.univ_product_univ, Finset.expect_product]
  refine bound.trans (mean_le fun a => mean_le fun b => ?_)
  exact (mean_le fun c => value V a b (σ c) h hw).trans (Fintype.expect_const _).le

end Shannon.Layer.Active.Wave
