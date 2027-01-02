module

public import Corners.Mix

/-!
# A uniform second-order lower bound

Writing t³ = 1+x gives the exact remainder
1 + 2x/3 − t² = (t−1)²(2t+1)/3. The bound below keeps the limiting
coefficient 1/9 and charges mixed terms separately.
-/

@[expose] public section
noncomputable section
namespace Corners.Gauss
open Real

def coeff (l : ℝ) := (3+4*l)/(3*(3-6*l)^2)

def delta (l x : ℝ) := (1+l*x)^(2/3:ℝ)-1

variable {l x y z : ℝ}

lemma near_one (hl : 0 ≤ l) (hu : l ≤ 1/4) (hx : |x| ≤ 2) : 0 ≤ 1+l*x := by
  nlinarith [(abs_le.mp hx).1]

lemma expand_one (hl : 0 ≤ l) (hu : l ≤ 1/4) (hx : |x| ≤ 2) :
    |delta l x| ≤ l*|x| ∧ 2/3*l*x-coeff l*l^2*x^2 ≤ delta l x := by
  let t := (1+l*x)^(1/3:ℝ)
  have hn := near_one hl hu hx
  have ht : 0 ≤ t := rpow_nonneg hn _
  have he : t^3 = 1+l*x := by
    unfold t
    rw [← rpow_mul_natCast hn, show (1/3:ℝ)*↑(3:ℕ) = 1 by norm_num, rpow_one]
  have hd : delta l x = t^2-1 := by
    rw [delta,show (2/3:ℝ) = (1/3:ℝ)*↑(2:ℕ) by norm_num,rpow_mul_natCast hn]
  have h : |t-1| *(t^2+t+1) = l*|x| := by
    rw [← abs_of_nonneg hl,← abs_mul,← abs_of_nonneg (show 0 ≤ t^2+t+1 by positivity),← abs_mul]
    congr 1
    linarith
  have hr : |t-1| ≤ 2*l :=
    (le_mul_of_one_le_right (abs_nonneg (t-1)) (by nlinarith : 1 ≤ t^2+t+1)).trans
      (h.le.trans (by nlinarith))
  constructor
  · rw [hd,← h,show t^2-1 = (t-1)*(t+1) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ t+1 by linarith)]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
  · have h₁ : 3-6*l ≤ t^2+t+1 := by nlinarith [(abs_le.mp hr).1,sq_nonneg (t-1)]
    have h₂ : 2*t+1 ≤ 3+4*l := by linarith [(abs_le.mp hr).2]
    have hm : 0 < 3-6*l := by linarith
    have hc : (2*t+1)/3 ≤ coeff l * (t^2+t+1)^2 := by
      unfold coeff
      field_simp
      apply (le_div_iff₀ (pow_pos (by linarith) 2)).mpr
      convert! mul_le_mul h₂ (pow_le_pow_left₀ hm.le h₁ 2) (sq_nonneg _) (by positivity) using 1 <;> ring
    have hk : l^2*x^2 = (t-1)^2*(t^2+t+1)^2 := by
      rw [← sq_abs x,← mul_pow,← h,mul_pow,sq_abs]
    have H := mul_le_mul_of_nonneg_left hc (sq_nonneg (t-1))
    rw [hd,mul_assoc (coeff l),hk]
    linarith

def charge (l x y : ℝ) := 2/3*l*x - coeff l*l^2*x^2 - 2*l^2*|x*y|

lemma expand_three (hl : 0 ≤ l) (hu : l ≤ 1/4) (hx : |x| ≤ 2)
    (hy : |y| ≤ 2) (hz : |z| ≤ 2) :
    1 + charge l x y + charge l y z + charge l z x ≤
      mix (1+l*x) (1+l*y) (1+l*z) := by
  have h₀ := near_one hl hu hx
  have h₁ := near_one hl hu hy
  have h₂ := near_one hl hu hz
  have e : mix (1+l*x) (1+l*y) (1+l*z) =
      (1+delta l x)*(1+delta l y)*(1+delta l z) := by
    rw [mix,mul_rpow (mul_nonneg h₀ h₁) h₂,mul_rpow h₀ h₁]
    simp [delta]
  have b {u v : ℝ} (ha : |u| ≤ 2) (hb : |v| ≤ 2) :
      |delta l u*delta l v| ≤ l^2*|u*v| := by
    rw [abs_mul,abs_mul,sq,mul_mul_mul_comm l]
    exact mul_le_mul (expand_one hl hu ha).1 (expand_one hl hu hb).1
      (abs_nonneg _) (by positivity)
  have c : |delta l x*delta l y*delta l z| ≤ l^2*|x*y| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      ((expand_one hl hu hz).1.trans (by nlinarith))).trans (b hx hy)
  rw [e]
  unfold charge
  linarith [(expand_one hl hu hx).2,(expand_one hl hu hy).2,(expand_one hl hu hz).2,
    (abs_le.mp (b hx hy)).1,(abs_le.mp (b hy hz)).1,(abs_le.mp (b hz hx)).1,
    (abs_le.mp c).1,mul_nonneg (sq_nonneg l) (abs_nonneg (y*z)),
    mul_nonneg (sq_nonneg l) (abs_nonneg (z*x))]

end Corners.Gauss
