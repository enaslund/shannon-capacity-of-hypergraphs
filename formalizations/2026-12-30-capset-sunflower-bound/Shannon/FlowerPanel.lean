module

public import Shannon.FlowerTable
public import Shannon.FlowerGeomBlocks

@[expose] public section

/-!
# A simultaneous choice of contacts

Log variables 0 through 6 represent the two six-site arms, the signed
unit price, the sunflower capacity, the five-site even block and the
two four-site blocks. Contact variables begin at 8.
-/

namespace Shannon.Flower.Wide
open Tensor Target
open Shannon.Flower.Stream

structure Panel (b : Book) where
  V : Global (Binary.sun 1)
  high : S V 1 1 ≤ 2
  level : ℕ
  saved : ℕ → ℝ
  x : ℕ → (g : Kind) → g.Index → ℝ
  law : ∀ i g, Contact (g.model.price V) (b.freq i g) (x i g)

namespace Panel

noncomputable def make (b : Book) (V : Global (Binary.sun 1)) (h : S V 1 1 ≤ 2) :
    Panel b := by
  have e (i : ℕ) (k : Kind) := (k.model.contactLaws V).exists_contact
    (p := b.freq i k) (fun j => (b.freq_pos i k j).le) (b.sum_freq i k)
  exact ⟨V,h,0,fun _ => 0,fun i k => (e i k).choose,fun i k => (e i k).choose_spec⟩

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
  | 0 => (Mask.P M.V)
  | 1 => (Mask.Q M.V)
  | 2 => A M.V 1 1 1
  | 3 => S M.V 1 1
  | 4 => (Mask.B M.V)
  | 5 => (Mask.W M.V)
  | 6 => (Mask.G M.V)
  | 7 => 1
  | i+8 =>
    let j := i/4
    let k := b.kind j
    M.x j k (entry k (i%4))

def delta : Wallet := ⟨fun i => Real.log (M.coord i),M.level,M.saved⟩

def extend (r : ℝ) : Panel b :=
  { M with level := M.level+1, saved := fun i => if i = M.level then r else M.saved i }

private lemma block_range (V : Global (Binary.sun 1)) (l : List ℕ) (h : l ≠ []) (e : l.length ≤ 128) :
    1/5000000000000000000 ≤ V.val (Mask.block l h) ∧ V.val (Mask.block l h) ≤ 128 := by
  obtain ⟨ha,hb⟩ := Mask.bounds V h
  exact ⟨(by norm_num : (1:ℝ)/5000000000000000000 ≤ 1).trans ha,
    hb.trans (by exact_mod_cast e)⟩

lemma range (i : ℕ) : 1/5000000000000000000 ≤ M.coord i ∧ M.coord i ≤ 128 := by
  match i with
  | 0 => exact block_range M.V Mask.odd (by decide) (by decide)
  | 1 => exact block_range M.V Mask.even (by decide) (by decide)
  | 2 => rw [coord]; constructor <;> linarith [M.lowerU,A_total M.V]
  | 3 => rw [coord]; constructor <;> linarith [M.lowerS,M.high]
  | 4 => exact block_range M.V Mask.five (by decide) (by decide)
  | 5 => exact block_range M.V Mask.four (by decide) (by decide)
  | 6 => exact block_range M.V Mask.side (by decide) (by decide)
  | 7 => rw [coord]; norm_num
  | i+8 =>
    rw [coord]
    exact ⟨(b.freq_low _ _ _).trans ((M.law _ _).le _),(M.xu _ _ _).trans (by norm_num)⟩

abbrev L := Quote.Valid M.delta

lemma direct (i : ℕ) : M.L (b.point i) (M.coord i) :=
  (Quote.valid_key (x := M.delta) (i := i) (u := M.coord i)
    (by linarith [(M.range i).1]) rfl).1

lemma inverse (i : ℕ) : M.L (b.inv i) (M.coord i)⁻¹ :=
  (Quote.valid_key (x := M.delta) (i := i) (u := M.coord i)
    (by linarith [(M.range i).1]) rfl).2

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
