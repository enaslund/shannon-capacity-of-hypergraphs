module

public import Shannon.ReturnCount
public import Shannon.ShortSlope

@[expose] public section

/-!
# The return price at the first two ranks
-/

noncomputable section
namespace Shannon.Axial.Wave
open Tensor Target Layer Layer.Active Flags

open Layer.Active.Return

variable {V : Global cap} {q c : ℝ} {ι : Type} [Fintype ι] {k : ℕ}


def leafRate (V : Global cap) (q : ℝ) := 0.118 * capacity C3 * blend V q

lemma leafRate_pos (V : Global cap) (hq : 0 ≤ q) (hq' : q ≤ 1) : 0 ≤ leafRate V q :=
  mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_capacity C3_diag)))
    (le_trans (by norm_num) (blend_bounds V hq hq').1)

lemma leafPrice (hΓ : capacity C3 ≤ 9/4) (hq : 0 ≤ q) (hq' : q ≤ 1) (hp : PointBound V q) :
    Leaf.Line V (leafRate V q) := by
  have h := prefix_bounds V hq hq' 2
  dsimp only at h
  let e := 31/32*(prefixPrice V q 2).2
  have he : 0 ≤ e := by unfold e; linarith
  have bound : RankBound V e := by
    refine Active.rank (b := 4) (v := (prefixPrice V q 2).2) ?_ (by decide) he
      (by unfold e; linarith) (by unfold e; norm_num)
    intro I inst
    exact (prefix_valid hq hq' I (((every_point I hp).restrict none).low) 2).1.bound.univ
  refine Leaf.slope he bound (leafRate_pos V hq hq') ?_ ?_
  · unfold leafRate
    have v := blend_bounds V hq hq'
    nlinarith only [mul_le_mul_of_nonneg_right hΓ (show 0 ≤ blend V q by linarith),v.2]
  · have u : 2.718282*0.118*blend V q ≤ e/3 := by
      unfold e
      linarith [(blend_le V hq hq').1]
    unfold leafRate
    linarith only [mul_le_mul_of_nonneg_left u (zero_le_one.trans (one_le_capacity C3_diag))]

def extraOne (V : Global cap) (c : ℝ) := discount V 0.45 * (1/2 * (c/2))
def extraTwo (V : Global cap) (c : ℝ) := discount V 0.15 * (3/4*extraOne V c)
def extraThree (V : Global cap) (c : ℝ) := discount V 0.045 * (7/8*extraTwo V c)
def extraFour (V : Global cap) (c : ℝ) := discount V 0.015 * (15/16*extraThree V c)

lemma extra_pos (V : Global cap) (hc : 0 ≤ c) :
    0 ≤ extraOne V c ∧ 0 ≤ extraTwo V c ∧ 0 ≤ extraThree V c ∧ 0 ≤ extraFour V c := by
  have h (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) : 0 ≤ discount V a := by
    unfold discount
    linarith only [ha',mul_le_mul_of_nonneg_left (rate_lower V) ha,ha]
  have u : 0 ≤ extraOne V c :=
    mul_nonneg (h _ (by norm_num) (by norm_num)) (by positivity)
  have v : 0 ≤ extraTwo V c :=
    mul_nonneg (h _ (by norm_num) (by norm_num)) (by positivity)
  have r : 0 ≤ extraThree V c :=
    mul_nonneg (h _ (by norm_num) (by norm_num)) (by positivity)
  exact ⟨u,v,r,mul_nonneg (h _ (by norm_num) (by norm_num)) (by positivity)⟩

lemma extra_second (hq : 1/4 ≤ q) (hp : Entry (ι → F) (some k) V q)
    (hc : 0 ≤ c) (h : Leaf.Line V c) :
    Return.Bound (ι → F) k V 2 (second V q) (extraTwo V c) := by
  have u : Return.Bound (ι → F) k V 1 (gateValue V q/8) (extraOne V c) := by
    have p : Marginal (E := ι → F) (γ := Unit) 0 (fun _ _ => True) 1 := by
      intro T _; simp [ind]
    have b := (Return.Bound.initial (n := k) (ι → F) h).reduce (e := 0.45)
      (by positivity) (v := q) (χ := fun (_ : Unit) _ => True) (p := 1)
      (by norm_num; linarith) p hp zero_lt_one le_rfl (by norm_num; linarith)
    dsimp only at b
    simp only [sub_self,zero_mul,zero_div,add_zero] at b
    convert b using 1
    · rw [gateValue,A,A,div_eq_inv_mul,← signed.scale V _ (by norm_num : 0 ≤ (8:ℝ)⁻¹)]
      congr 1
      funext i
      fin_cases i <;> simp <;> ring
    · unfold extraOne discount; ring
  have w := (Projective.full V 15 ι).restrict (some k)
  have p : Marginal (E := ι → F) (γ := Unit) 1 (fun _ _ => True) 1 := by
    intro U _; simp [ind]
  have hl : 2+q ≤ gateValue V q := signed.lower V ![1,2+q,2+q] 1
  have b := u.reduce (e := 0.15) (extra_pos V hc).1 (p := 1)
    (v := Projective.fraction V 15) (by norm_num; linarith [(Projective.range V 15).1])
    p w.low zero_lt_one le_rfl (by norm_num; linarith [(Projective.range V 15).1])
  dsimp only at b
  simp only [sub_self,zero_mul,zero_div,add_zero] at b
  convert b using 1
  · unfold second arm
    congr 1 <;> ring
  · unfold extraTwo discount; ring

end Shannon.Axial.Wave
