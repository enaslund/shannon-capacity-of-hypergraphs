module

public import Shannon.Contacts
public import Shannon.LogTangent

@[expose] public section

/-!
# Tangent prices for binary comparisons and products

Each frequency picks a supporting point on the same ordered valuation.
The price list starts with five application-specific values, followed
by the two coordinates of each point. Clipping both the frequencies and
the numerical references gives a uniform bound on log displacements.
-/

namespace Shannon.Axial
open Tensor Target Tangent

namespace Grid
variable (s : List ℕ)

def tick (i : ℕ) := max 1000000 (min (s[i]?.getD 500000000) 999000000)

lemma tick_pos (i : ℕ) : 0 < tick s i := by unfold tick; omega
lemma tick_high (i : ℕ) : tick s i < 1000000000 := by unfold tick; omega

noncomputable def freq (i : ℕ) : ℝ := tick s i / 1000000000

lemma freq_bounds (i : ℕ) : 1/1000 ≤ freq s i ∧ freq s i ≤ 999/1000 := by
  have ha : (1000000:ℝ) ≤ tick s i := by exact_mod_cast (show 1000000 ≤ tick s i by unfold tick; omega)
  have hb : (tick s i:ℝ) ≤ 999000000 := by exact_mod_cast (show tick s i ≤ 999000000 by unfold tick; omega)
  unfold freq
  constructor <;> linarith

end Grid

/-- A common choice of witnesses, with bounds on the auxiliary variables. -/
structure Panel (T : Graph) (s : List ℕ) where
  V : Global T
  t : ℕ → Contact V
  chosen : ∀ i, (t i).p = Grid.freq s i
  aux : ℕ → ℝ
  limits : ∀ i < 5, 1/1000 ≤ aux i ∧ aux i ≤ 128

theorem contacts {T : Graph} (V : Global T) (s : List ℕ) :
    ∃ t : ℕ → Contact V, ∀ i, (t i).p = Grid.freq s i := by
  have ex (i : ℕ) := Contact.exists_at V (show 0 < Grid.freq s i by linarith [(Grid.freq_bounds s i).1])
    (by linarith [(Grid.freq_bounds s i).2])
  exact Classical.axiomOfChoice ex

abbrev Book := ℕ → ℕ

def ref (b : Book) (i : ℕ) := max (scale/1000) (min (b i) (128*scale))

def xKey (i : ℕ) := i*2+5
def yKey (i : ℕ) := (i*2+1)+5

def X (b : Book) (i : ℕ) := Price.direct (ref b) (xKey i)
def Y (b : Book) (i : ℕ) := Price.direct (ref b) (yKey i)
def IX (b : Book) (i : ℕ) := Price.inverse (ref b) (xKey i)
def IY (b : Book) (i : ℕ) := Price.inverse (ref b) (yKey i)
def N (n : ℕ) := Price.fixed n 1
scoped instance : Mul Price := ⟨Price.mul⟩
scoped instance : Add Price := ⟨Price.add⟩

def power (u : Price) : ℕ → Price
  | 0 => N 1
  | n+1 => power u n * u

scoped instance : Pow Price ℕ := ⟨power⟩

def ratio (b : Book) (i : ℕ) := X b i * IY b i

namespace Grid
variable (s : List ℕ)

def share (i : ℕ) := Price.fixed (tick s i) 1000000000
def rest (i : ℕ) := Price.fixed (1000000000-tick s i) 1000000000

def support (b : Book) (i : ℕ) (a c : Price) :=
  share s i * IX b i * a + rest s i * IY b i * c

/-- Retain the first arm of a signed extension and cancel the
cost of the additional binary position. -/
def extend (b : Book) (i l : ℕ) (a u v : Price) :=
  support s b l (ratio b i * v) (ratio b i * a + u) * Y b i

end Grid
noncomputable section

namespace Panel
open Grid

variable {T : Graph} {s : List ℕ} (M : Panel T s) (b : Book)

def value : ℕ → ℝ
  | i+5 => if i%2 = 0 then (M.t (i/2)).x else (M.t (i/2)).y
  | i => M.aux i

def delta (i : ℕ) := Real.log (M.value i) - Real.log (ref b i / (scale:ℝ))

private theorem value_range (i : ℕ) : 1/1000 ≤ M.value i ∧ M.value i ≤ 128 := by
  match i with
  | 0 => exact M.limits 0 (by decide)
  | 1 => exact M.limits 1 (by decide)
  | 2 => exact M.limits 2 (by decide)
  | 3 => exact M.limits 3 (by decide)
  | 4 => exact M.limits 4 (by decide)
  | i+5 =>
    have h := freq_bounds s (i/2)
    rw [← M.chosen] at h
    rw [value]
    split
    · constructor <;> linarith [(M.t (i/2)).px,(M.t (i/2)).x_le]
    · constructor <;> linarith [(M.t (i/2)).py,(M.t (i/2)).y_le]

theorem bounded : Bounded (M.delta b) := by
  intro i
  have hu := M.value_range i
  have hl : scale/1000 ≤ ref b i := le_max_left _ _
  have hh : ref b i ≤ 128*scale :=
    max_le (by decide) (min_le_right _ _)
  have hv : 1/1000 ≤ ref b i / (scale:ℝ) := by
    rw [le_div_iff₀ Price.scale_pos]
    norm_num [scale] at hl ⊢
    exact_mod_cast hl
  have hv' : ref b i / (scale:ℝ) ≤ 128 := by
    rw [div_le_iff₀ Price.scale_pos]
    exact_mod_cast hh
  exact log_gap hu ⟨hv,hv'⟩ (by norm_num) (by norm_num [radius])

def Valid (a : Price) (u : ℝ) := Price.Valid (M.delta b) a u

variable {M b} {a c : Price} {u v : ℝ}

lemma Valid.pos (h : M.Valid b a u) : 0 < u := h.1

lemma Valid.mono (h : M.Valid b a u) (e : u ≤ v) : M.Valid b a v :=
  Price.Valid.mono h e

lemma Valid.mul (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (a*c) (u*v) := Price.Valid.mul ha hc

lemma Valid.add (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (a+c) (u+v) := Price.Valid.add (M.bounded b) ha hc

variable (M b)

lemma fixed {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    M.Valid b (Price.fixed n m) ((n:ℝ)/m) :=
  Price.valid_fixed _ hn hm

lemma num {n : ℕ} (hn : 0 < n) : M.Valid b (N n) n := by
  simpa only [N,Nat.cast_one,div_one] using M.fixed b hn (by decide : 0 < 1)

lemma one : M.Valid b (N 1) 1 := by simpa using M.num b (by decide : 0 < 1)

lemma direct (i : ℕ) : M.Valid b (Price.direct (ref b) i) (M.value i) :=
  Price.valid_direct (by linarith [(M.value_range i).1]) rfl

lemma inverse (i : ℕ) : M.Valid b (Price.inverse (ref b) i) (M.value i)⁻¹ :=
  Price.valid_inverse (by linarith [(M.value_range i).1])
    (lt_of_lt_of_le (by decide : 0 < scale/1000) (le_max_left _ _)) rfl

lemma x (i : ℕ) : M.Valid b (X b i) (M.t i).x := by
  have h := M.direct b (xKey i)
  rw [xKey,value,ite_eq_left (by omega),show i*2/2=i by omega] at h
  exact h

lemma y (i : ℕ) : M.Valid b (Y b i) (M.t i).y := by
  have h := M.direct b (yKey i)
  rw [yKey,value,ite_eq_right (by omega),show (i*2+1)/2=i by omega] at h
  exact h

lemma ix (i : ℕ) : M.Valid b (IX b i) (M.t i).x⁻¹ := by
  have h := M.inverse b (xKey i)
  rw [xKey,value,ite_eq_left (by omega),show i*2/2=i by omega] at h
  exact h

lemma iy (i : ℕ) : M.Valid b (IY b i) (M.t i).y⁻¹ := by
  have h := M.inverse b (yKey i)
  rw [yKey,value,ite_eq_right (by omega),show (i*2+1)/2=i by omega] at h
  exact h

lemma vratio (i : ℕ) : M.Valid b (ratio b i) (M.t i).v := by
  rw [Contact.v,div_eq_mul_inv]
  exact (M.x b i).mul (M.iy b i)

lemma weight (i : ℕ) : M.Valid b (share s i) (M.t i).p := by
  rw [M.chosen]
  simpa only [share,freq,Nat.cast_ofNat] using M.fixed b (tick_pos s i) (by decide : 0 < 1000000000)

lemma other (i : ℕ) : M.Valid b (rest s i) (1-(M.t i).p) := by
  rw [M.chosen,freq]
  have h := M.fixed b (Nat.sub_pos_of_lt (tick_high s i)) (by decide : 0 < 1000000000)
  rw [Nat.cast_sub (tick_high s i).le,Nat.cast_ofNat,sub_div,div_self (by norm_num)] at h
  exact h

variable {M b}

lemma Valid.pow (h : M.Valid b a u) (n : ℕ) : M.Valid b (a^n) (u^n) := by
  induction n with
  | zero => rw [pow_zero]; exact M.one b
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma Valid.support (ha : M.Valid b a u) (hc : M.Valid b c v) (i : ℕ) :
    M.Valid b (Grid.support s b i a c) (S M.V u v) := by
  have e := (M.t i).line ha.pos.le hc.pos
  simp only [div_eq_mul_inv] at e
  exact ((((M.weight b i).mul (M.ix b i)).mul ha).add
    (((M.other b i).mul (M.iy b i)).mul hc)).mono e

lemma Valid.extend {d : Price} {w : ℝ} (ha : M.Valid b a u)
    (hc : M.Valid b c v) (hd : M.Valid b d w) (i l : ℕ) :
    M.Valid b (Grid.extend s b i l a c d) (A M.V u v w) := by
  have z := M.vratio b i
  have line := (z.mul hd).support ((z.mul ha).add hc) l
  have h := signed_step M.V ha.pos hc.pos hd.pos z.pos
  have e := le_trans
    (signed.lower M.V ![u,S M.V ((M.t i).v*w) ((M.t i).v*u+v),S M.V ((M.t i).v*v) w] 1) h
  rw [Contact.value] at e
  have g := (line.mono e).mul (M.y b i)
  rw [one_div,inv_mul_eq_div,div_mul_cancel₀ _ (M.t i).yp.ne'] at g
  exact g

lemma two (M : Panel T s) (b : Book) : M.Valid b (N 2) 2 := by
  simpa using M.num b (by decide : 0 < 2)

end Panel
end
variable {α : Type} (b : Book) (price : α → Price)

def batch : List (ℕ × α) → Bill
  | [] => Bill.zero
  | (n,r)::l => (Bill.pay n (price r)).plus (batch l)

/-- The last comparison, paid at the scale of the stated denominator,
is conditional on the negation of the desired conclusion. -/
def total (l : List (ℕ × α)) (n d : ℕ) :=
  (batch price l).plus (Bill.pay d (Price.direct (ref b) 3 * Price.fixed d n))

theorem Panel.contradiction {T : Graph} {s : List ℕ} (M : Panel T s)
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {l : List (ℕ × α)}
    (check : (total b price l n d).wins = true)
    (rows : ∀ r, M.Valid b (price r) 1)
    {u : ℝ} (γ : M.Valid b (Price.direct (ref b) 3) u) (he : u ≤ (n:ℝ)/d) : False := by
  have sound : Bill.Sound (M.delta b) (batch price l) := by
    clear check
    induction l with
    | nil => exact Bill.sound_zero
    | cons r l ih =>
      obtain ⟨k,r⟩ := r
      exact (Bill.sound_pay k (rows r) le_rfl).plus ih
  have q : u * ((d:ℝ)/n) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity)]
    exact (le_div_iff₀ (by positivity)).mp he
  have g := Bill.sound_pay d (γ.mul (M.fixed b hd hn)) q
  exact Bill.Sound.no_win (M.bounded b) (sound.plus g) check

end Shannon.Axial
