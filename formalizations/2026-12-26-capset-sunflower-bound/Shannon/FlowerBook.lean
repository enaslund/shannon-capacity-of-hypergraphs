module

public import Shannon.AdmValPoint
public import Shannon.Contacts
public import Shannon.FlowerGeomSpec
public import Shannon.FlowerQuote

@[expose] public section

/-!
# A common list of binary and signed contacts

The first five logarithmic variables are the two six-site arms, the
signed unit price, the sunflower capacity and the price of the pairs
and quadruples on five sites. The remaining slots hold three coordinates
per signed contact, then two per binary contact. A contact with equal
arm frequencies uses the same variable for both arms.

The tables use little-endian words. References have 80 bits and
denominator 10²⁰.
Every table denotes valid data. Frequencies have denominator 10¹² and
are kept away from the endpoints for uniform control of log errors.
-/

namespace Shannon.Flower.Wide
open Tensor Target
open Tangent (scale radius Bounded Price)

def word (bits data i : ℕ) := (data >>> (bits*i)) % (2^bits)

structure Book where
  last : ℕ
  binary : ℕ
  signed : ℕ
  refs : ℕ
  quads : ℕ

def ticks := 1000000000000
def small := 1000000000
noncomputable def freq (n : ℕ) : ℝ := n / (ticks : ℝ)

structure Law where
  p : ℕ
  q : ℕ
  r : ℕ

namespace Book

variable (b : Book)

def t (i : ℕ) := max small (min (word 40 b.binary i) (ticks-small))

def s (i : ℕ) : Law :=
  let j := 2*(i%(b.last+1))
  let p := word 40 b.signed j
  let q := word 40 b.signed (j+1)
  if small ≤ p ∧ small ≤ q ∧ p+q+small ≤ ticks then ⟨p,q,ticks-(p+q)⟩
  else ⟨500000000000,250000000000,250000000000⟩

def ref (i : ℕ) := max (scale/1000) (min (word 80 b.refs i) (128*scale))

def sx (i : ℕ) := 3*(i%(b.last+1))+5
def sy (i : ℕ) := b.sx i + 1
def sz (i : ℕ) := if (b.s i).q = (b.s i).r then b.sy i else b.sx i + 2

def tx (i : ℕ) := 2*i+3*(b.last+1)+5
def ty (i : ℕ) := b.tx i + 1

def point (i : ℕ) : Quote := .amount (Price.direct b.ref i)
def inv (i : ℕ) : Quote := .amount (Price.inverse b.ref i)

lemma t_range (i : ℕ) : small ≤ b.t i ∧ b.t i + small ≤ ticks := by
  unfold t small ticks
  omega

lemma s_range (i : ℕ) : small ≤ (b.s i).p ∧ small ≤ (b.s i).q ∧ small ≤ (b.s i).r ∧
    (b.s i).p + (b.s i).q + (b.s i).r = ticks := by
  unfold s small ticks
  dsimp only
  split <;> dsimp only <;> omega

lemma s_mod (i : ℕ) : b.s (i%(b.last+1)) = b.s i := by simp only [s,Nat.mod_mod]

end Book

lemma freq_low {n : ℕ} (h : small ≤ n) : 1/1000 ≤ freq n := by
  have h' : (small:ℝ) ≤ n := by exact_mod_cast h
  unfold freq
  change (1000000000:ℝ) ≤ n at h'
  norm_num [ticks]
  linarith

lemma freq_pos {n : ℕ} (h : small ≤ n) : 0 < freq n := by linarith [freq_low h]

lemma total_binary (b : Book) (i : ℕ) : freq (ticks-b.t i) = 1-freq (b.t i) := by
  have h := (b.t_range i).2
  unfold freq
  rw [Nat.cast_sub (by omega)]
  norm_num [ticks]
  ring

lemma total_signed (b : Book) (i : ℕ) :
    freq (b.s i).p + freq (b.s i).q + freq (b.s i).r = 1 := by
  unfold freq
  rw [← add_div,← add_div,← Nat.cast_add,← Nat.cast_add,(b.s_range i).2.2.2]
  norm_num [ticks]

structure Panel (b : Book) where
  V : Global (Binary.sun 1)
  g : Geometry V
  high : S V 1 1 ≤ 2
  t : ℕ → Axial.Contact V
  s : ℕ → AdmVal.Point V
  ht : ∀ i, (t i).p = freq (b.t i)
  hs : ∀ i, (s i).p = freq (b.s i).p ∧ (s i).q = freq (b.s i).q ∧
    (s i).r = freq (b.s i).r
  periodic : ∀ i, s (i%(b.last+1)) = s i

namespace Panel

variable {b : Book}

theorem make (b : Book) {V : Global (Binary.sun 1)} (g : Geometry V)
    (h : S V 1 1 ≤ 2) : Nonempty (Panel b) := by
  have t (i : ℕ) : ∃ t : Axial.Contact V, t.p = freq (b.t i) := by
    obtain ⟨a,d⟩ := b.t_range i
    refine Axial.Contact.exists_at V (freq_pos a) (sub_pos.mp ?_)
    rw [← total_binary]
    exact freq_pos (by omega)
  have s (i : ℕ) := AdmVal.Point.exists_at V (freq_pos (b.s_range i).1)
    (freq_pos (b.s_range i).2.1) (freq_pos (b.s_range i).2.2.1) (total_signed b i)
  obtain ⟨t,ht⟩ := Classical.axiomOfChoice t
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice s
  refine ⟨⟨V,g,h,t,fun i => s (i%(b.last+1)),ht,?_,?_⟩⟩
  · intro i
    simpa only [Book.s_mod] using hs (i%(b.last+1))
  · intro i
    simp only [Nat.mod_mod]

noncomputable section
variable (M : Panel b)

def coord : ℕ → ℝ
  | 0 => M.g.P
  | 1 => M.g.Q
  | 2 => A M.V 1 1 1
  | 3 => S M.V 1 1
  | 4 => M.g.B
  | i+5 =>
    if i < 3*(b.last+1) then
      if i%3 = 0 then (M.s (i/3)).x
      else if i%3 = 1 then (M.s (i/3)).y else (M.s (i/3)).z
    else
      let j := i-3*(b.last+1)
      if j%2 = 0 then (M.t (j/2)).x else (M.t (j/2)).y

def delta (i : ℕ) := Real.log (M.coord i) - Real.log (b.ref i / (scale:ℝ))

lemma range (i : ℕ) : 1/1000 ≤ M.coord i ∧ M.coord i ≤ 128 := by
  match i with
  | 0 => rw [coord]; constructor <;> linarith [M.g.pP,M.g.uP]
  | 1 => rw [coord]; constructor <;> linarith [M.g.pQ,M.g.uQ]
  | 2 =>
    have h : 1 ≤ A M.V 1 1 1 := signed.lower M.V ![_,_,_] 0
    rw [coord]
    constructor <;> linarith [A_total M.V]
  | 3 =>
    rw [coord]
    constructor <;> linarith [M.high,Axial.second_le M.V 1 1]
  | 4 => rw [coord]; constructor <;> linarith [M.g.pB,M.g.uB]
  | i+5 =>
    rw [coord]
    split
    · obtain ⟨hp,hq,hr⟩ := M.hs (i/3)
      obtain ⟨ha,hc,hd,_⟩ := b.s_range (i/3)
      split
      · constructor <;> linarith only [hp,freq_low ha,(M.s (i/3)).px,(M.s (i/3)).x_le]
      split
      · constructor <;> linarith only [hq,freq_low hc,(M.s (i/3)).qy,(M.s (i/3)).y_le]
      · constructor <;> linarith only [hr,freq_low hd,(M.s (i/3)).rz,(M.s (i/3)).z_le]
    · let j := (i-3*(b.last+1))/2
      obtain ⟨ha,hc⟩ := b.t_range j
      have h := freq_low (n := ticks-b.t j) (by omega)
      rw [total_binary,← M.ht] at h
      dsimp only
      split
      · constructor <;> linarith only [M.ht j,freq_low ha,(M.t j).px,(M.t j).x_le]
      · constructor <;> linarith only [h,(M.t j).py,(M.t j).y_le]

lemma bounded : Bounded M.delta := by
  intro i
  have hl : scale/1000 ≤ b.ref i := le_max_left _ _
  have hh : b.ref i ≤ 128*scale := max_le (by decide) (min_le_right _ _)
  have hv : 1/1000 ≤ b.ref i / (scale:ℝ) := by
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
    ((show 0 < scale/1000 by decide).trans_le (le_max_left _ _)) rfl

lemma cx (i : ℕ) : M.coord (b.tx i) = (M.t i).x := by
  rw [Book.tx,coord,ite_eq_right (by omega)]
  dsimp only
  rw [ite_eq_left (by omega),show (2*i+3*(b.last+1)-3*(b.last+1))/2 = i by omega]

lemma cy (i : ℕ) : M.coord (b.ty i) = (M.t i).y := by
  rw [Book.ty,Book.tx,show 2*i+3*(b.last+1)+5+1 = 2*i+3*(b.last+1)+1+5 by omega,
    coord,ite_eq_right (by omega)]
  dsimp only
  rw [ite_eq_right (by omega),show (2*i+3*(b.last+1)+1-3*(b.last+1))/2 = i by omega]

lemma ca (i : ℕ) : M.coord (b.sx i) = (M.s i).x := by
  have h := Nat.mod_lt i (show 0 < b.last+1 by omega)
  rw [Book.sx,coord,ite_eq_left (by omega),ite_eq_left (by omega),
    show 3*(i%(b.last+1))/3 = i%(b.last+1) by omega,M.periodic]

lemma cb (i : ℕ) : M.coord (b.sy i) = (M.s i).y := by
  have h := Nat.mod_lt i (show 0 < b.last+1 by omega)
  rw [Book.sy,Book.sx,show 3*(i%(b.last+1))+5+1 = 3*(i%(b.last+1))+1+5 by omega,
    coord,ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    show (3*(i%(b.last+1))+1)/3 = i%(b.last+1) by omega,M.periodic]

lemma cc (i : ℕ) : M.coord (b.sz i) = (M.s i).z := by
  unfold Book.sz
  split
  next e =>
    rw [M.cb]
    exact (M.s i).tied (by rw [(M.hs i).2.1,(M.hs i).2.2,e])
  · have h := Nat.mod_lt i (show 0 < b.last+1 by omega)
    rw [Book.sx,show 3*(i%(b.last+1))+5+2 = 3*(i%(b.last+1))+2+5 by omega,
      coord,ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      show (3*(i%(b.last+1))+2)/3 = i%(b.last+1) by omega,M.periodic]

end
end Panel
end Shannon.Flower.Wide
