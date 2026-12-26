module

public import Shannon.PointPrices
public import Shannon.CapPair

@[expose] public section

/-!
# Ranges for the first four prescribed ranks

At the three unrestricted returns the origin weight must lie in [0,1].
The same estimates show that the fourth prescribed fraction lies in
[0,1/2], as needed to continue the recurrence.
-/

namespace Shannon.CapFull

open Tensor Target

variable {V : Global cap} {k : ℝ}

namespace Early

lemma point_top (V : Global cap) (m : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    Points.price V m z / 2^m ≤ 1 := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^m),one_mul]
  refine ((Points.model m).upper V (w := Points.w m z) (by
    intro j; unfold Points.w; split; exact hz.1; exact zero_le_one)).trans ?_
  calc
    _ ≤ ∑ _ : Fin m → Flags.F, (1:ℝ) := Finset.sum_le_sum (by
      intro i _; unfold Points.w; split; exact hz.2; exact le_rfl)
    _ = _ := by simp [Flags.F,ZMod.card]

variable (g : Gains V k)
include g

lemma zero : L0 V k ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold L0; positivity,
    (point_zero g (le_refl 3)).trans (point_top V 3 ⟨le_rfl,zero_le_one⟩)⟩

lemma keep {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) : L V k z ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold L; positivity,
    (point_price g (le_refl 3) hz.1 hz.2).trans (point_top V 3 hz)⟩

omit g in
lemma half {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) : P V z ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (ordered.nonneg V _) (by norm_num),?_⟩
  have hu : S V 1 z ≤ 1+z := by
    simpa [Fin.sum_univ_two,S] using ordered.upper V (w := ![1,z])
      (by intro i; fin_cases i <;> simp [hz.1])
  unfold P
  linarith only [hu,hz.2]

lemma M_box : 0 < M V k ∧ M V k ≤ 48 := by
  have h := half (V := V) (half (V := V) (half (V := V) (half (V := V) (zero g))))
  have hp : 0 < H V k := by norm_num [H,div_eq_mul_inv]; linarith only [h.1]
  have he := Layer.pair_le V (by norm_num : (0:ℝ) < 12) hp
  have hn : 0 ≤ A V 12 (H V k) (H V k) := signed.nonneg V _
  have ht : H V k ≤ 36/(1-1/128) := by norm_num [H,div_eq_mul_inv]; linarith only [h.2]
  unfold M
  constructor <;> linarith only [hn,he,ht]

lemma one_box : f1 V k ∈ Set.Icc (0:ℝ) 1 := by
  unfold f1
  constructor <;> linarith only [(M_box g).1,(M_box g).2]

lemma I_box : 0 < I V k ∧ I V k ≤ 43 := by
  have h := half (V := V) (half (V := V) (zero g))
  norm_num [I,eps,div_eq_mul_inv]
  constructor <;> linarith only [(zero g).1,(zero g).2,h.1,h.2,g.box.1,g.box.2]

lemma R1_box {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) : R1 V k z ∈ Set.Icc (0:ℝ) 1 := by
  have h := half (V := V) (half (V := V) (half (V := V) (keep g hz)))
  have hu : i V k ≤ 55 :=
    (Layer.pair_le V (by norm_num) (I_box g).1).trans (by linarith only [(I_box g).2])
  have hn : 0 ≤ i V k := signed.nonneg V _
  unfold R1 eps
  constructor <;> linarith only [hu,hn,h.1,h.2]

lemma two_box : 0 < f2 V k ∧ f2 V k ≤ 1/2 := by
  have h : v1 V k ∈ Set.Icc (0:ℝ) 1 := R1_box g (R1_box g (one_box g))
  have hT : 0 < T V k ∧ T V k ≤ 180/P1 := by
    norm_num [T,P1,eps,div_eq_mul_inv]
    constructor <;> linarith only [h.1,h.2,(M_box g).1,(M_box g).2]
  have hn : 0 ≤ t V k := signed.nonneg V _
  have hu : t V k ≤ 12+180/P1 :=
    (Layer.pair_le V (by norm_num) hT.1).trans (add_le_add le_rfl hT.2)
  unfold f2
  unfold P1 eps at hu ⊢
  constructor <;> linarith only [hu,hn]

lemma R2_box {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) : R2 V k z ∈ Set.Icc (0:ℝ) 1 := by
  have h := keep g hz
  have hu : a V k ≤ 228 :=
    (Layer.pair_le V (by norm_num) (by linarith only [(M_box g).1] : 0 < 9*M V k/2)).trans
      (by linarith only [(M_box g).2])
  have hn : 0 ≤ a V k := signed.nonneg V _
  unfold R2
  constructor <;> linarith only [hu,hn,h.1,h.2]

lemma three_box : 0 < f3 V k ∧ f3 V k ≤ 1/2 := by
  have hz : f2 V k ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(two_box g).1.le, (two_box g).2.trans (by norm_num)⟩
  have h : v2 V k ∈ Set.Icc (0:ℝ) 1 := R2_box g (R2_box g hz)
  have hW : 0 < W V k ∧ W V k ≤ 756/P2 := by
    norm_num [W,P2,div_eq_mul_inv]
    constructor <;> linarith only [h.1,h.2,(two_box g).1,(two_box g).2]
  have hn : 0 ≤ s V k := signed.nonneg V _
  have hu : s V k ≤ 12+756/P2 :=
    (Layer.pair_le V (by norm_num) hW.1).trans (add_le_add le_rfl hW.2)
  unfold f3
  unfold P2 at hu ⊢
  constructor <;> linarith only [hu,hn]

lemma R3_box {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) : R3 V k z ∈ Set.Icc (0:ℝ) 1 := by
  have h := keep g hz
  have hB : 0 < B V k ∧ B V k ≤ 816 := by
    unfold B
    constructor <;> linarith only [(two_box g).1,(two_box g).2]
  have hu : b V k ≤ 828 :=
    (Layer.pair_le V (by norm_num) hB.1).trans (by linarith only [hB.2])
  have hn : 0 ≤ b V k := signed.nonneg V _
  unfold R3
  constructor <;> linarith only [hu,hn,h.1,h.2]

end Early

open Early

theorem four_box (g : Gains V k) : 0 ≤ f4 V k ∧ f4 V k ≤ 1/2 := by
  have hz : f3 V k ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(three_box g).1.le, (three_box g).2.trans (by norm_num)⟩
  have h : v3 V k ∈ Set.Icc (0:ℝ) 1 := R3_box g (R3_box g hz)
  have hC : 0 < C V k ∧ C V k ≤ 3060/P3 := by
    norm_num [C,P3,div_eq_mul_inv]
    constructor <;> linarith only [h.1,h.2,(three_box g).1,(three_box g).2]
  have hn : 0 ≤ c V k := signed.nonneg V _
  have hu : c V k ≤ 12+3060/P3 :=
    (Layer.pair_le V (by norm_num) hC.1).trans (add_le_add le_rfl hC.2)
  unfold f4
  unfold P3 at hu ⊢
  constructor <;> linarith only [hu,hn]

end Shannon.CapFull
