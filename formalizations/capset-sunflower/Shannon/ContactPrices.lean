module

public import Shannon.Contacts
public import Shannon.LogTangent

@[expose] public section

/-!
# Tangent prices for binary comparisons and products

The two grids specify supporting points on the ordered and ternary
lines. After six auxiliary variables, each block of four keys names
the two coordinates of one contact of each kind. Bounds on the
frequencies and reference values bound the logarithmic displacements.
-/

namespace Shannon.Axial
open Tensor Target Tangent

namespace Grid

/-- Store a table with `w` bits per entry in a single integer. -/
def pack (w : ℕ) (xs : List ℕ) := xs.foldr (fun x n => x + (n <<< w)) 0

def read (w t i : ℕ) := (t >>> (i * w)) % (1 <<< w)

variable (s : ℕ → ℕ)

/-- Frequencies are in millionths, clipped to the interval [0.001, 0.999]. -/
def tick (i : ℕ) := max 1000 (min (s i) 999000)

lemma tick_pos (i : ℕ) : 0 < tick s i := by unfold tick; omega
lemma tick_high (i : ℕ) : tick s i < 1000000 := by unfold tick; omega

noncomputable def freq (i : ℕ) : ℝ := tick s i / 1000000

lemma freq_bounds (i : ℕ) : 1 / 1000 ≤ freq s i ∧ freq s i ≤ 999 / 1000 := by
  have ha : (1000 : ℝ) ≤ tick s i := by
    exact_mod_cast (show 1000 ≤ tick s i by unfold tick; omega)
  have hb : (tick s i : ℝ) ≤ 999000 := by
    exact_mod_cast (show tick s i ≤ 999000 by unfold tick; omega)
  unfold freq
  constructor <;> linarith

end Grid

/-- A common choice of witnesses, with bounds on the auxiliary variables. -/
structure Panel (T : Graph) (s k : ℕ → ℕ) where
  V : Global T
  t : ℕ → Contact V
  chosen : ∀ i, (t i).p = Grid.freq s i
  tr : ℕ → TritContact V
  chosenTr : ∀ i, (tr i).p = Grid.freq k i
  aux : ℕ → ℝ
  limits : ∀ i, 1 / 1000 ≤ aux i ∧ aux i ≤ 128

theorem contacts {T : Graph} (V : Global T) (s : ℕ → ℕ) :
    ∃ t : ℕ → Contact V, ∀ i, (t i).p = Grid.freq s i := by
  have ex (i : ℕ) := Contact.exists_at V
    (show 0 < Grid.freq s i by linarith [(Grid.freq_bounds s i).1])
    (by linarith [(Grid.freq_bounds s i).2])
  exact Classical.axiomOfChoice ex

theorem tritContacts {T : Graph} (V : Global T) (s : ℕ → ℕ) :
    ∃ t : ℕ → TritContact V, ∀ i, (t i).p = Grid.freq s i := by
  have ex (i : ℕ) := TritContact.exists_at V
    (show 0 < Grid.freq s i by linarith [(Grid.freq_bounds s i).1])
    (by linarith [(Grid.freq_bounds s i).2])
  exact Classical.axiomOfChoice ex

/-- The keys identify variables. The slots give their order in the packed
linear form. We check each lookup as we use it, so no separate proof that
the two maps are inverse is needed. -/
structure Book where
  slot : ℕ → ℕ
  key : ℕ → ℕ
  entry : ℕ → ℕ

def ref (b : Book) (i : ℕ) := max (scale / 1000) (min (b.entry i) (128 * scale))

def Book.direct (b : Book) (i : ℕ) :=
  if b.key (b.slot i) = i then Price.direct (ref b) (b.slot i) else Price.fixed 0 1

def Book.inverse (b : Book) (i : ℕ) :=
  if b.key (b.slot i) = i then Price.inverse (ref b) (b.slot i) else Price.fixed 0 1

def xKey (i : ℕ) := i * 6 + 6
def yKey (i : ℕ) := (i * 6 + 1) + 6
def aKey (i : ℕ) := (i * 6 + 2) + 6
def bKey (i : ℕ) := (i * 6 + 3) + 6

def X (b : Book) (i : ℕ) := b.direct (xKey i)
def Y (b : Book) (i : ℕ) := b.direct (yKey i)
def IX (b : Book) (i : ℕ) := b.inverse (xKey i)
def IY (b : Book) (i : ℕ) := b.inverse (yKey i)
def TA (b : Book) (i : ℕ) := b.direct (aKey i)
def TB (b : Book) (i : ℕ) := b.direct (bKey i)
def IA (b : Book) (i : ℕ) := b.inverse (aKey i)
def IB (b : Book) (i : ℕ) := b.inverse (bKey i)
def N (n : ℕ) := Price.fixed n 1
scoped instance : Mul Price := ⟨Price.mul⟩
scoped instance : Add Price := ⟨Price.add⟩

def power (u : Price) : ℕ → Price
  | 0 => N 1
  | n + 1 => power u n * u

scoped instance : Pow Price ℕ := ⟨power⟩

def ratio (b : Book) (i : ℕ) := X b i * IY b i

namespace Grid
variable (s : ℕ → ℕ)

def share (i : ℕ) := Price.fixed (tick s i) 1000000
def rest (i : ℕ) := Price.fixed (1000000 - tick s i) 1000000

def support (b : Book) (i : ℕ) (a c : Price) :=
  share s i * IX b i * a + rest s i * IY b i * c

end Grid
noncomputable section

namespace Panel
open Grid

variable {T : Graph} {s k : ℕ → ℕ} (M : Panel T s k) (b : Book)

def value : ℕ → ℝ
  | i + 6 =>
    if i % 6 = 0 then (M.t (i / 6)).x else
    if i % 6 = 1 then (M.t (i / 6)).y else
    if i % 6 = 2 then (M.tr (i / 6)).a else
    if i % 6 = 3 then (M.tr (i / 6)).b else M.aux (i + 6)
  | i => M.aux i

lemma value_aux {i : ℕ} (hi : i < 6) : M.value i = M.aux i := by
  unfold value
  split <;> first | rfl | omega

def delta (i : ℕ) := Real.log (M.value (b.key i)) - Real.log (ref b i / (scale : ℝ))

private theorem value_range (i : ℕ) : 1 / 2000 ≤ M.value i ∧ M.value i ≤ 128 := by
  rcases lt_or_ge i 6 with hi | hi
  · rw [M.value_aux hi]
    exact (M.limits i).imp_left (le_trans (by norm_num))
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have h := freq_bounds s (i / 6)
    have g := freq_bounds k (i / 6)
    rw [← M.chosen] at h
    rw [← M.chosenTr] at g
    rw [value]
    split
    · constructor <;> linarith [(M.t (i / 6)).px, (M.t (i / 6)).x_le]
    split
    · constructor <;> linarith [(M.t (i / 6)).py, (M.t (i / 6)).y_le]
    split
    · constructor <;> linarith [(M.tr (i / 6)).pa, (M.tr (i / 6)).a_le]
    split
    · constructor <;> linarith [(M.tr (i / 6)).pb, (M.tr (i / 6)).b_le]
    · exact (M.limits _).imp_left (le_trans (by norm_num))

theorem bounded : Bounded (M.delta b) := by
  intro i
  have hu := M.value_range (b.key i)
  have hl : scale / 1000 ≤ ref b i := le_max_left _ _
  have hh : ref b i ≤ 128 * scale :=
    max_le (by decide) (min_le_right _ _)
  have hv : 1 / 1000 ≤ ref b i / (scale : ℝ) := by
    rw [le_div_iff₀ Price.scale_pos]
    norm_num [scale] at hl ⊢
    exact_mod_cast hl
  have hv' : ref b i / (scale : ℝ) ≤ 128 := by
    rw [div_le_iff₀ Price.scale_pos]
    exact_mod_cast hh
  exact log_gap hu ⟨by linarith, hv'⟩ (by norm_num) (by norm_num [radius])

def Valid (a : Price) (u : ℝ) := Price.Valid (M.delta b) a u

variable {M b} {a c : Price} {u v : ℝ}

lemma Valid.pos (h : M.Valid b a u) : 0 < u := h.1

lemma Valid.mono (h : M.Valid b a u) (e : u ≤ v) : M.Valid b a v :=
  Price.Valid.mono h e

lemma Valid.mul (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (a * c) (u * v) := Price.Valid.mul ha hc

lemma Valid.add (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (a + c) (u + v) := Price.Valid.add (M.bounded b) ha hc

variable (M b)

lemma fixed {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    M.Valid b (Price.fixed n m) ((n : ℝ) / m) :=
  Price.valid_fixed _ hn hm

lemma num {n : ℕ} (hn : 0 < n) : M.Valid b (N n) n := by
  simpa only [N, Nat.cast_one, div_one] using M.fixed b hn (by decide : 0 < 1)

/-- A positive rational constant, with positivity checked at the call site. -/
lemma rational (n d : ℕ) (hn : 0 < n := by decide) (hd : 0 < d := by decide) :
    M.Valid b (Price.fixed n d) ((n : ℝ) / d) :=
  M.fixed b hn hd

/-- Read an integer literal directly as a real numeral in the price rules. -/
lemma literal (n : ℕ) [n.AtLeastTwo] : M.Valid b (N n) (OfNat.ofNat n : ℝ) := by
  rw [← Nat.cast_ofNat]
  exact M.num b (NeZero.pos n)

lemma one : M.Valid b (N 1) 1 := by simpa using M.num b (by decide : 0 < 1)

lemma unitRatio {x : ℝ} (hx : 0 < x) : M.Valid b (N 1) (x / x) := by
  rw [div_self hx.ne']
  exact M.one b

lemma direct (i : ℕ) : M.Valid b (b.direct i) (M.value i) := by
  have h : 0 < M.value i := by linarith [(M.value_range i).1]
  unfold Book.direct
  split
  next he => exact Price.valid_direct h (by simp [delta, he])
  · exact ⟨h, by simp [Price.fixed]⟩

lemma inverse (i : ℕ) : M.Valid b (b.inverse i) (M.value i)⁻¹ := by
  have h : 0 < M.value i := by linarith [(M.value_range i).1]
  unfold Book.inverse
  split
  next he =>
    refine Price.valid_inverse h ?_ ?_
    · exact lt_of_lt_of_le (by decide : 0 < scale / 1000) (le_max_left _ _)
    simp [delta, he]
  · exact ⟨inv_pos.mpr h, by simp [Price.fixed]⟩

private lemma value_x (i : ℕ) : M.value (xKey i) = (M.t i).x := by
  rw [xKey, value, show (i * 6) % 6 = 0 by omega, show (i * 6) / 6 = i by omega]
  rfl

private lemma value_y (i : ℕ) : M.value (yKey i) = (M.t i).y := by
  rw [yKey, value, show (i * 6 + 1) % 6 = 1 by omega, show (i * 6 + 1) / 6 = i by omega]
  rfl

private lemma value_a (i : ℕ) : M.value (aKey i) = (M.tr i).a := by
  rw [aKey, value, show (i * 6 + 2) % 6 = 2 by omega, show (i * 6 + 2) / 6 = i by omega]
  rfl

private lemma value_b (i : ℕ) : M.value (bKey i) = (M.tr i).b := by
  rw [bKey, value, show (i * 6 + 3) % 6 = 3 by omega, show (i * 6 + 3) / 6 = i by omega]
  rfl

lemma x (i : ℕ) : M.Valid b (X b i) (M.t i).x := by
  rw [← M.value_x i]
  exact M.direct b _

lemma y (i : ℕ) : M.Valid b (Y b i) (M.t i).y := by
  rw [← M.value_y i]
  exact M.direct b _

lemma trA (i : ℕ) : M.Valid b (TA b i) (M.tr i).a := by
  rw [← M.value_a i]
  exact M.direct b _

lemma trB (i : ℕ) : M.Valid b (TB b i) (M.tr i).b := by
  rw [← M.value_b i]
  exact M.direct b _

lemma ix (i : ℕ) : M.Valid b (IX b i) (M.t i).x⁻¹ := by
  rw [← M.value_x i]
  exact M.inverse b _

lemma iy (i : ℕ) : M.Valid b (IY b i) (M.t i).y⁻¹ := by
  rw [← M.value_y i]
  exact M.inverse b _

lemma ia (i : ℕ) : M.Valid b (IA b i) (M.tr i).a⁻¹ := by
  rw [← M.value_a i]
  exact M.inverse b _

lemma ib (i : ℕ) : M.Valid b (IB b i) (M.tr i).b⁻¹ := by
  rw [← M.value_b i]
  exact M.inverse b _

lemma vratio (i : ℕ) : M.Valid b (ratio b i) (M.t i).v := by
  rw [Contact.v, div_eq_mul_inv]
  exact (M.x b i).mul (M.iy b i)

private lemma share_ok (l : ℕ → ℕ) (i : ℕ) : M.Valid b (share l i) (freq l i) := by
  simpa only [share, freq, Nat.cast_ofNat] using M.rational b (tick l i) 1000000 (tick_pos l i)

private lemma rest_ok (l : ℕ → ℕ) (i : ℕ) : M.Valid b (rest l i) (1 - freq l i) := by
  have h := M.rational b _ 1000000 (Nat.sub_pos_of_lt (tick_high l i))
  rw [Nat.cast_sub (tick_high l i).le, Nat.cast_ofNat, sub_div, div_self (by norm_num)] at h
  exact h

lemma weight (i : ℕ) : M.Valid b (share s i) (M.t i).p := by
  rw [M.chosen]
  exact M.share_ok b s i

lemma other (i : ℕ) : M.Valid b (rest s i) (1 - (M.t i).p) := by
  rw [M.chosen]
  exact M.rest_ok b s i

lemma trWeight (i : ℕ) : M.Valid b (share k i) (M.tr i).p := by
  rw [M.chosenTr]
  exact M.share_ok b k i

lemma trOther (i : ℕ) : M.Valid b (rest k i) (1 - (M.tr i).p) := by
  rw [M.chosenTr]
  exact M.rest_ok b k i

variable {M b}

lemma Valid.pow (h : M.Valid b a u) (n : ℕ) : M.Valid b (a ^ n) (u ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact M.one b
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma Valid.support (ha : M.Valid b a u) (hc : M.Valid b c v) (i : ℕ) :
    M.Valid b (Grid.support s b i a c) (S M.V u v) := by
  have e := (M.t i).line ha.pos.le hc.pos
  simp only [div_eq_mul_inv] at e
  exact ((((M.weight b i).mul (M.ix b i)).mul ha).add
    (((M.other b i).mul (M.iy b i)).mul hc)).mono e

lemma two (M : Panel T s k) (b : Book) : M.Valid b (N 2) 2 := by
  simpa using M.num b (by decide : 0 < 2)

end Panel
end

end Shannon.Axial
