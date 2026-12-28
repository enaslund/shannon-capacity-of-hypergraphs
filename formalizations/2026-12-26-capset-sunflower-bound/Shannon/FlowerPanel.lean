module

public import Shannon.FlowerTable
public import Shannon.FlowerRates

@[expose] public section

/-!
# A simultaneous choice of contacts

Log variables 0 through 6 represent the two six-site arms, the signed
unit price, the sunflower capacity, the five-site even block and the
two four-site blocks. Contact variables begin at 8.
-/

namespace Shannon.Flower.Wide
open Tensor Target
open Tangent (scale radius Bounded Price)

structure Panel (b : Book) where
  V : Global (Binary.sun 1)
  g : Frame V
  high : S V 1 1 ≤ 2
  x : ℕ → (g : Kind) → g.Index → ℝ
  law : ∀ i g, Contact (g.model.price V) (b.freq i g) (x i g)

namespace Panel

noncomputable def make (b : Book) {V : Global (Binary.sun 1)} (g : Frame V) (h : S V 1 1 ≤ 2) :
    Panel b := by
  have e (i : ℕ) (k : Kind) := (k.model.contactLaws V).exists_contact
    (p := b.freq i k) (fun j => (b.freq_pos i k j).le) (b.sum_freq i k)
  exact ⟨V,g,h,fun i k => (e i k).choose,fun i k => (e i k).choose_spec⟩

noncomputable section
variable {b : Book} (M : Panel b)

lemma xp (i : ℕ) (g : Kind) (j : g.Index) : 0 < M.x i g j :=
  (b.freq_pos i g j).trans_le ((M.law i g).le j)

lemma xu (i : ℕ) (g : Kind) (j : g.Index) : M.x i g j ≤ 1 :=
  (g.model.lower M.V (M.x i g) j).trans_eq (M.law i g).unit

lemma lowerU : 1 ≤ A M.V 1 1 1 := signed.lower M.V ![1,1,1] 0
lemma lowerS : 1 ≤ S M.V 1 1 := ordered.lower M.V ![1,1] 1

def entry (g : Kind) (j : ℕ) : g.Index := Fin.ofNat g.size j

def coord : ℕ → ℝ
  | 0 => M.g.P
  | 1 => M.g.Q
  | 2 => A M.V 1 1 1
  | 3 => S M.V 1 1
  | 4 => M.g.B
  | 5 => M.g.W
  | 6 => M.g.G
  | 7 => 1
  | i+8 =>
    let j := i/4
    let k := b.kind j
    M.x j k (entry k (i%4))

def delta (i : ℕ) := Real.log (M.coord i) - Real.log (b.ref i / (scale:ℝ))

lemma range (i : ℕ) : 1/5000000 ≤ M.coord i ∧ M.coord i ≤ 128 := by
  match i with
  | 0 => rw [coord]; constructor <;> linarith [M.g.pP,M.g.uP]
  | 1 => rw [coord]; constructor <;> linarith [M.g.pQ,M.g.uQ]
  | 2 => rw [coord]; constructor <;> linarith [M.lowerU,A_total M.V]
  | 3 => rw [coord]; constructor <;> linarith [M.lowerS,M.high]
  | 4 => rw [coord]; constructor <;> linarith [M.g.pB,M.g.uB]
  | 5 => rw [coord]; constructor <;> linarith [M.g.pW,M.g.uW]
  | 6 => rw [coord]; constructor <;> linarith [M.g.pG,M.g.uG]
  | 7 => rw [coord]; norm_num
  | i+8 =>
    rw [coord]
    exact ⟨(b.freq_low _ _ _).trans ((M.law _ _).le _),(M.xu _ _ _).trans (by norm_num)⟩

lemma bounded : Bounded M.delta := by
  intro i
  have hl : scale/5000000 ≤ b.ref i := le_max_left _ _
  have hh : b.ref i ≤ 128*scale := max_le (by decide) (min_le_right _ _)
  have hv : 1/5000000 ≤ b.ref i / (scale:ℝ) := by
    rw [le_div_iff₀ Price.scale_pos]
    norm_num [scale] at hl ⊢
    exact_mod_cast hl
  have hv' : b.ref i / (scale:ℝ) ≤ 128 := by
    rw [div_le_iff₀ Price.scale_pos]
    exact_mod_cast hh
  exact Tangent.log_gap (M.range i) ⟨hv,hv'⟩ (by norm_num) (by norm_num [radius])

abbrev L := Quote.Valid M.delta

lemma direct (i : ℕ) : M.L (b.point i) (M.coord i) :=
  Price.valid_direct (by linarith [(M.range i).1]) rfl

lemma inverse (i : ℕ) : M.L (b.inv i) (M.coord i)⁻¹ :=
  Price.valid_inverse (by linarith [(M.range i).1])
    ((show 0 < scale/5000000 by decide).trans_le (le_max_left _ _)) rfl

lemma coord_slot (i : ℕ) (g : Kind) (h : b.kind i = g) (j : g.Index) :
    M.coord (b.slot i g j) = M.x i g j := by
  have tie : M.x i g (b.representative i g j) = M.x i g j := by
    unfold Book.representative
    split
    next he =>
      exact Kind.tied (M.law i g) (b.freq_pos i g) (b.sum_freq i g) (by
        simp only [Book.freq,he.1])
    · rfl
  have hk : g.size ≤ 4 := by cases g <;> decide
  rw [← tie]
  let l := b.representative i g j
  have hl : l.val < 4 := l.isLt.trans_le hk
  rw [Book.slot,coord]
  rw [show (4*i+l.val)/4 = i by omega,show (4*i+l.val)%4 = l.val by omega]
  subst g
  have e : entry (b.kind i) l.val = l := Fin.ext (Nat.mod_eq_of_lt l.isLt)
  rw [e]

lemma point (i : ℕ) (g : Kind) (j : g.Index) : M.L (b.atPoint i g j) (M.x i g j) := by
  unfold Book.atPoint
  split
  next h => simpa only [M.coord_slot i g h j] using M.direct (b.slot i g j)
  · exact (M.xp i g j).le

lemma coeff (i : ℕ) (g : Kind) (j : g.Index) :
    M.L (b.coeff i g j) (b.freq i g j / M.x i g j) := by
  unfold Book.coeff
  split
  next h =>
    rw [div_eq_mul_inv]
    refine (Quote.Valid.ratio (b.total_pos i g)).mul ?_
    simpa only [M.coord_slot i g h j] using M.inverse (b.slot i g j)
  · exact (div_pos (b.freq_pos i g j) (M.xp i g j)).le

end
end Panel
end Shannon.Flower.Wide
