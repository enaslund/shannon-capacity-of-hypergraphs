module

public import Shannon.CapFullDef
public import Shannon.CapPair

@[expose] public section

/-!
# Intervals for the signed prices

Only small residual coefficients use these intervals in the numerical
check. All bounds here are for the actual prices of a common valuation.
-/
noncomputable section
namespace Shannon.CapFull
open Tensor (Global)
open Target

variable (V : Global cap) {k : ℝ}

private lemma ordered_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : S V a b ≤ a + b := by
  have u := ordered.upper V (w := ![a,b]) (by intro i; fin_cases i <;> assumption)
  simpa [S,Fin.sum_univ_two] using u

private lemma unit_le (hi : capacity C3 ≤ 2.24222) : S V 1 1 ≤ 1.625 := by
  have sec := (bounds V).convex.secant_mono (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (by norm_num : (0:ℝ) ≤ 2))
    one_ne_zero (by norm_num) (by norm_num)
  have h₀ := (bounds V).upper 0 le_rfl
  norm_num at sec h₀
  linarith only [h₀,sec,two V,hi]

theorem P_bounds (hi : capacity C3 ≤ 2.24222) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    P V z ∈ Set.Icc (1/2:ℝ) 0.8125 := by
  have ht := (S_mono V 1 zero_le_one (Set.mem_Ici.mpr hz.1)
    (Set.mem_Ici.mpr zero_le_one) hz.2).trans (unit_le V hi)
  have hl : 1 ≤ S V 1 z := ordered.lower V ![1,z] 0
  unfold P
  constructor <;> linarith

private lemma square {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 48) :
    Real.sqrt (S V (S V 16 a) b)/8 ∈ Set.Icc (1/2:ℝ) 1 := by
  have ht : 16 ≤ S V 16 a := ordered.lower V ![16,a] 0
  have hl := ht.trans (show S V 16 a ≤ S V (S V 16 a) b from ordered.lower V ![S V 16 a,b] 0)
  have hu := ordered_le V (a := S V 16 a) (by linarith) hb
  have hi : S V (S V 16 a) b ≤ 64 := by linarith [ordered_le V (a := 16) (by norm_num) ha]
  have rm := Real.sqrt_le_sqrt hl
  have rM := Real.sqrt_le_sqrt hi
  rw [show Real.sqrt (16:ℝ) = 4 by norm_num] at rm
  rw [show Real.sqrt (64:ℝ) = 8 by norm_num] at rM
  constructor <;> linarith

variable (hk : k ∈ Set.Icc (0.0956:ℝ) 0.25)
include hk

theorem L0_bounds : L0 V k ∈ Set.Icc (1/2:ℝ) 1 :=
  square V (by norm_num) (by linarith [hk.1]) (by linarith [hk.2])

theorem L_bounds {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    L V k z ∈ Set.Icc (1/2:ℝ) 1 := by
  have h₁ : 1 ≤ S V 1 z := ordered.lower V ![1,z] 0
  have h₂ : S V 1 z ≤ 2 := by linarith [ordered_le V (a := 1) zero_le_one hz.1,hz.2]
  have h₃ := mul_le_mul hk.2 h₂ (by linarith) (by norm_num)
  have h₄ : 0 < k := by linarith [hk.1]
  have h₅ : 0 < S V 1 z := by linarith
  unfold L
  apply square V
  · linarith
  · positivity
  · linarith

variable (hi : capacity C3 ≤ 2.24222)
include hi

omit hk hi in
private lemma unit {a : ℝ} {u : ℝ} (h : a ∈ Set.Icc (1/2:ℝ) u) (hu : u ≤ 1 := by norm_num) :
    a ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by linarith [h.1], h.2.trans hu⟩

theorem H_bounds : H V k ∈ Set.Icc (24:ℝ) 36 := by
  have p₁ := P_bounds V hi (unit (L0_bounds V hk))
  have p₂ := P_bounds V hi (unit p₁)
  have p₃ := P_bounds V hi (unit p₂)
  have p₄ := P_bounds V hi (unit p₃)
  norm_num [H]
  constructor <;> linarith [p₄.1,p₄.2]

omit hk hi in
private lemma signed_bounds {x a b : ℝ} (hx : x ∈ Set.Icc a b) (ha : 0 < a) :
    A V 12 x x ∈ Set.Icc a (b+12) :=
  ⟨hx.1.trans (signed.lower V ![12,x,x] 1),
    (Layer.pair_le V (by norm_num) (ha.trans_le hx.1)).trans (by linarith [hx.2])⟩

theorem M_bounds : M V k ∈ Set.Icc (24:ℝ) 48 := by
  have h := signed_bounds V (H_bounds V hk hi) (by norm_num)
  have l := P_bounds V hi (unit (P_bounds V hi (unit (P_bounds V hi
    (unit (P_bounds V hi (unit (L0_bounds V hk))))))))
  have h' : 30 ≤ H V k := by norm_num [H]; linarith [l.1]
  have h₁ : 30 ≤ A V 12 (H V k) (H V k) := h'.trans (signed.lower V ![12,H V k,H V k] 1)
  unfold M
  constructor <;> linarith [h₁,h.2]

theorem f1_bounds : f1 V k ∈ Set.Icc (0:ℝ) 1 := by
  unfold f1
  constructor <;> linarith [(M_bounds V hk hi).1,(M_bounds V hk hi).2]

theorem I_bounds : I V k ∈ Set.Icc (24:ℝ) 44 := by
  have h := L0_bounds V hk
  have p := P_bounds V hi (unit (P_bounds V hi (unit h)))
  norm_num [I,eps]
  constructor <;> linarith [h.1,h.2,p.1,p.2,hk.1,hk.2]

theorem i_bounds : i V k ∈ Set.Icc (24:ℝ) 56 :=
  by simpa [i,show (44:ℝ)+12 = 56 by norm_num] using signed_bounds V (I_bounds V hk hi) (by norm_num)

theorem R1_bounds {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    R1 V k z ∈ Set.Icc (0:ℝ) 1 := by
  have p := P_bounds V hi (unit (P_bounds V hi (unit (P_bounds V hi (unit (L_bounds V hk hz))))))
  have h := i_bounds V hk hi
  unfold R1 eps
  constructor <;> linarith [p.1,p.2,h.1,h.2]

theorem v1_bounds : v1 V k ∈ Set.Icc (0:ℝ) 1 :=
  R1_bounds V hk hi (R1_bounds V hk hi (f1_bounds V hk hi))

theorem T_bounds : T V k ∈ Set.Icc (90:ℝ) 230 := by
  have h := M_bounds V hk hi
  have g := v1_bounds V hk hi
  norm_num [T,P1,eps]
  constructor <;> linarith [h.1,h.2,g.1,g.2]

theorem t_bounds : t V k ∈ Set.Icc (90:ℝ) 242 :=
  by simpa [t,show (230:ℝ)+12 = 242 by norm_num] using signed_bounds V (T_bounds V hk hi) (by norm_num)

theorem f2_bounds : f2 V k ∈ Set.Icc (0.1:ℝ) 0.6 := by
  have h := t_bounds V hk hi
  unfold f2 P1 eps
  constructor <;> linarith [h.1,h.2]

theorem a_bounds : a V k ∈ Set.Icc (108:ℝ) 228 := by
  have h := M_bounds V hk hi
  simpa [a,show (216:ℝ)+12 = 228 by norm_num] using signed_bounds V (x := 9*M V k/2) (a := 108) (b := 216)
    (by constructor <;> linarith [h.1,h.2]) (by norm_num)

theorem R2_bounds {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    R2 V k z ∈ Set.Icc (0:ℝ) 1 := by
  have h := L_bounds V hk hz
  have p := a_bounds V hk hi
  unfold R2
  constructor <;> linarith [h.1,h.2,p.1,p.2]

theorem v2_bounds : v2 V k ∈ Set.Icc (0:ℝ) 1 := by
  have h := f2_bounds V hk hi
  exact R2_bounds V hk hi (R2_bounds V hk hi (by constructor <;> linarith [h.1,h.2]))

theorem W_bounds : W V k ∈ Set.Icc (100:ℝ) 1000 := by
  have h := f2_bounds V hk hi
  have p := v2_bounds V hk hi
  norm_num [W,P2]
  constructor <;> linarith [h.1,h.2,p.1,p.2]

theorem s_bounds : s V k ∈ Set.Icc (100:ℝ) 1012 := by
  simpa [s,show (1000:ℝ)+12 = 1012 by norm_num] using signed_bounds V (W_bounds V hk hi) (by norm_num)

theorem f3_bounds : f3 V k ∈ Set.Icc (0.05:ℝ) 0.65 := by
  have h := s_bounds V hk hi
  unfold f3 P2
  constructor <;> linarith [h.1,h.2]

theorem B_bounds : B V k ∈ Set.Icc (100:ℝ) 980 := by
  have h := f2_bounds V hk hi
  unfold B
  constructor <;> linarith [h.1,h.2]

theorem b_bounds : b V k ∈ Set.Icc (100:ℝ) 992 := by
  simpa [b,show (980:ℝ)+12 = 992 by norm_num] using signed_bounds V (B_bounds V hk hi) (by norm_num)

theorem R3_bounds {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    R3 V k z ∈ Set.Icc (0:ℝ) 1 := by
  have h := L_bounds V hk hz
  have p := b_bounds V hk hi
  unfold R3
  constructor <;> linarith [h.1,h.2,p.1,p.2]

theorem v3_bounds : v3 V k ∈ Set.Icc (0:ℝ) 1 := by
  have h := f3_bounds V hk hi
  exact R3_bounds V hk hi (R3_bounds V hk hi (by constructor <;> linarith [h.1,h.2]))

theorem C_bounds : C V k ∈ Set.Icc (200:ℝ) 4500 := by
  have h := f3_bounds V hk hi
  have p := v3_bounds V hk hi
  norm_num [C,P3]
  constructor <;> linarith [h.1,h.2,p.1,p.2]

theorem c_bounds : c V k ∈ Set.Icc (200:ℝ) 4512 := by
  simpa [c,show (4500:ℝ)+12 = 4512 by norm_num] using signed_bounds V (C_bounds V hk hi) (by norm_num)

theorem f4_bounds : f4 V k ∈ Set.Icc (0.01:ℝ) 1 := by
  have h := c_bounds V hk hi
  unfold f4 P3
  constructor <;> linarith [h.1,h.2]

theorem D_bounds : D V k ∈ Set.Icc (200:ℝ) 24960 := by
  have h := f4_bounds V hk hi
  unfold D
  constructor <;> linarith [h.1,h.2]

theorem d_bounds : d V k ∈ Set.Icc (200:ℝ) 24972 := by
  simpa [d,show (24960:ℝ)+12 = 24972 by norm_num] using signed_bounds V (D_bounds V hk hi) (by norm_num)

theorem U6_bounds : U6 V k ∈ Set.Icc (200:ℝ) 100000 := by
  have h := d_bounds V hk hi
  unfold U6 extend
  constructor <;> linarith [h.1,h.2]

theorem v6_bounds : v6 V k ∈ Set.Icc (200:ℝ) 100012 := by
  simpa [v6,show (100000:ℝ)+12 = 100012 by norm_num] using signed_bounds V (U6_bounds V hk hi) (by norm_num)

theorem U7_bounds : U7 V k ∈ Set.Icc (200:ℝ) 500000 := by
  have h := v6_bounds V hk hi
  unfold U7 extend
  constructor <;> linarith [h.1,h.2]

theorem v7_bounds : v7 V k ∈ Set.Icc (200:ℝ) 500012 := by
  simpa [v7,show (500000:ℝ)+12 = 500012 by norm_num] using signed_bounds V (U7_bounds V hk hi) (by norm_num)

theorem U8_bounds : U8 V k ∈ Set.Icc (200:ℝ) 2100000 := by
  have h := v7_bounds V hk hi
  unfold U8 extend
  constructor <;> linarith [h.1,h.2]

theorem v8_bounds : v8 V k ∈ Set.Icc (200:ℝ) 2100012 := by
  simpa [v8,show (2100000:ℝ)+12 = 2100012 by norm_num] using signed_bounds V (U8_bounds V hk hi) (by norm_num)

theorem U9_bounds : U9 V k ∈ Set.Icc (200:ℝ) 10000000 := by
  have h := v8_bounds V hk hi
  unfold U9 extend
  constructor <;> linarith [h.1,h.2]

theorem v9_bounds : v9 V k ∈ Set.Icc (200:ℝ) 10000012 := by
  simpa [v9,show (10000000:ℝ)+12 = 10000012 by norm_num] using signed_bounds V (U9_bounds V hk hi) (by norm_num)

end Shannon.CapFull
