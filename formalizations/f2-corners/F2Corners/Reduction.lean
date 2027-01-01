module

public import F2Corners.Axes

/-!
# The finite construction

Compress the low bit and then the four-bit color given the low bit.
The same matrix is used on all three axes at each stage. Send the
entire color on x, its rank above the low bit on y, and just its low
bit on z. The three selected indices finish the symbol strings.
-/

@[expose] public section
noncomputable section
namespace F2Corners

open scoped Classical
open Word Fintype Real

variable {S J : Type} [Fintype J] {u : J → Triple S} {c : S → Color} {m n : ℕ}

abbrev Colors (u : J → Triple S) (c : S → Color) (f : Triple S → S) :=
  Word (c ∘ f ∘ u)

abbrev Lows (u : J → Triple S) (c : S → Color) (f : Triple S → S) :=
  Word (low ∘ c ∘ f ∘ u)

def color (c : S → Color) (f : Triple S → S) (w : Word u) : Colors u c f :=
  map c (map f w)

def bit (c : S → Color) (f : Triple S → S) (w : Word u) : Lows u c f :=
  map low (color c f w)

def flatten {v : J → Color} (w : Word v) : Bits (J × Fin 4) := fun i => w.val i.1 i.2

omit [Fintype J] in
lemma flatten_inj {v : J → Color} : Function.Injective (flatten (v := v)) :=
  fun _ _ h => Word.ext (funext fun i => funext fun j => congrFun h (i,j))

/-- An indexed family surviving all five restrictions. -/
structure Selection (u : J → Triple S) (c : S → Color) (m n : ℕ)
    (T : Finset (Word u)) where
  a : Axis.Index u c x yz T
  b : Axis.Index u c y xz T
  d : Axis.Index u c z xy T
  L : J → Bits (Fin m)
  H : J × Fin 4 → Bits (Fin n)
  decodeL : Reads (bit c y) (fun _ => ()) (fun i => image L (bit c y i).val) T
  decodeH : Reads (color c z) (bit c z) (fun i => image H (flatten (color c z i))) T

abbrev XLabel (u : J → Triple S) (c : S → Color) :=
  Colors u c x × Axis.Record u c x yz
abbrev YLabel (u : J → Triple S) (c : S → Color) :=
  Fin (fan (c ∘ y ∘ u) low) × Axis.Record u c y xz
abbrev ZLabel (u : J → Triple S) (c : S → Color) :=
  Lows u c z × Axis.Record u c z xy

namespace Selection

variable {T : Finset (Word u)} (R : Selection u c m n T)

def lowBlock (h : Colored u c) : Block T where
  K := Fin m
  x i := image R.L (bit c x i.val).val
  y i := image R.L (bit c y i.val).val
  z i := image R.L (bit c z i.val).val
  sum i := by
    rw [← image_add]
    exact congrArg (image R.L) (funext fun j => congrFun (h.word i.val j) 0)

def highBlock (h : Colored u c) : Block T where
  K := Fin n
  x i := image R.H (flatten (color c x i.val))
  y i := image R.H (flatten (color c y i.val))
  z i := image R.H (flatten (color c z i.val))
  sum i := by
    rw [← image_add]
    exact congrArg (image R.H) (funext fun j => congrFun (h.word i.val j.1) j.2)

def filling (h : Colored u c) (rigid : Rigid u) :
    Filling T (XLabel u c) (YLabel u c) (ZLabel u c) where
  low := R.lowBlock h
  high := R.highBlock h
  x i := (color c x i.val, R.a.write i.val)
  y i := (rank low (color c y i.val), R.b.write i.val)
  z i := (bit c z i.val, R.d.write i.val)
  readLow i j k a :=
    ⟨congrArg (fun w => image R.L (map low w).val) (Prod.mk.inj a.1).1,
      congrArg (fun w => image R.L (Word.val w)) (Prod.mk.inj a.2.2).1⟩
  readHigh i j k a lo := by
    have he := R.decodeL i i.property k k.property rfl lo.2.1
    have hy := rank_inj (g := low) (v := color c y i.val) (w := color c y k.val)
      he (Prod.mk.inj a.2.1).1
    exact ⟨congrArg (fun w => image R.H (flatten w)) (Prod.mk.inj a.1).1,
      congrArg (fun w => image R.H (flatten w)) hy⟩
  finish i j k a lo hi := by
    obtain ⟨ax, bx⟩ := Prod.mk.inj a.1
    obtain ⟨ay, by'⟩ := Prod.mk.inj a.2.1
    obtain ⟨az, bz⟩ := Prod.mk.inj a.2.2
    have he := R.decodeL i i.property k k.property rfl lo.2.1
    have hy := rank_inj (g := low) (v := color c y i.val) (w := color c y k.val) he ay
    have hz := R.decodeH j j.property k k.property az hi.2.2
    have e := rigid.indep R.a.isolated R.b.isolated R.d.isolated i.property j.property k.property
      ⟨R.a.read i i.property j j.property ax bx, R.b.read i i.property k k.property hy by',
        R.d.read j j.property k k.property hz bz⟩
    exact ⟨Subtype.ext e.1, Subtype.ext e.2⟩

end Selection

omit [Fintype J] in
private lemma fiber_le {A B : Type} [Fintype A] (p : A → B) (b : B) :
    card {a // p a = b} ≤ card A := Fintype.card_subtype_le _

/-- Choose matrices and lists successively. At each restriction only the
number of surviving fillings matters. -/
theorem select (u : J → Triple S) (c : S → Color)
    (hl : 2 * card (Lows u c y) ≤ 2 ^ m) (hh : 2 * fan (c ∘ z ∘ u) low ≤ 2 ^ n) :
    ∃ T : Finset (Word u), Nonempty (Selection u c m n T) ∧
      card (Word u) ≤ 2 ^ 11 * fan u yz * fan u xz * fan u xy * T.card := by
  obtain ⟨T₁, _, h₁, ⟨a⟩⟩ := Axis.select u c x yz Finset.univ
  obtain ⟨T₂, s₂, h₂, ⟨b⟩⟩ := Axis.select u c y xz T₁
  obtain ⟨T₃, s₃, h₃, ⟨d⟩⟩ := Axis.select u c z xy T₂
  obtain ⟨L, T₄, s₄, h₄, e⟩ := compress (m := m) (bit (u := u) c y)
    (fun _ => ()) Word.val (fun _ _ => Word.ext) T₃
    (fun _ => (Nat.mul_le_mul_left _ (fiber_le _ _)).trans hl)
  obtain ⟨H, T, s₅, h₅, f⟩ := compress (m := n) (color (u := u) c z)
    (map low) flatten flatten_inj T₄ (fun w => by rw [card_fiber]; exact hh)
  let s := s₅.trans s₄
  refine ⟨T, ⟨a.restrict ((s.trans s₃).trans s₂), b.restrict (s.trans s₃), d.restrict s, L, H,
    fun i hi j hj => e i (s₅ hi) j (s₅ hj), f⟩, ?_⟩
  rw [Finset.card_univ] at h₁
  calc
    _ ≤ 8 * fan u yz * (8 * fan u xz * (8 * fan u xy * (2 * (2 * T.card)))) :=
      h₁.trans (Nat.mul_le_mul_left _ <| h₂.trans <| Nat.mul_le_mul_left _ <|
        h₃.trans <| Nat.mul_le_mul_left _ <| h₄.trans <| Nat.mul_le_mul_left _ h₅)
    _ = _ := by ring

/-- The total reduction on the three axes, in log cardinality. -/
def loss (u : J → Triple S) := log (fan u yz) + log (fan u xz) + log (fan u xy)

/-- Log count of the two omitted records. -/
def width (u : J → Triple S) (c : S → Color) :=
  size (Lows u c y) + log (fan (c ∘ z ∘ u) low)

/-- Log count of all three symbol lists after reduction. -/
def demand (u : J → Triple S) :=
  size (Word (x ∘ u)) + size (Word (y ∘ u)) + size (Word (z ∘ u)) - loss u

lemma label_cost (h : Colored u c) :
    size (XLabel u c) + size (YLabel u c) + size (ZLabel u c) ≤
      3 * log 2 + demand u - width u c := by
  obtain ⟨hx, hy, hz⟩ := h.axes
  have : NeZero (fan (c ∘ y ∘ u) low) := ⟨(fan_pos _ _).ne'⟩
  unfold XLabel YLabel ZLabel
  rw [size_prod, size_prod, size_prod, show size (Fin (fan (c ∘ y ∘ u) low)) =
    log (fan (c ∘ y ∘ u) low) by rw [size, card_fin]]
  unfold demand loss width
  rw [log_fan (c ∘ y ∘ u), log_fan (c ∘ z ∘ u)]
  unfold Colors Lows
  linarith only [hx.cost, hy.cost, hz.cost]

/-- Round a log count up to whole bits and allow one bit for hashing. -/
lemma bits_needed {q : ℕ} (hq : 0 < q) :
    ∃ m : ℕ, 0 < m ∧ 2 * q ≤ 2 ^ m ∧ log q + log 2 ≤ m * log 2 ∧
      (m : ℝ) * log 2 ≤ log q + 2 * log 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let m := ⌈log q / log 2⌉₊ + 1
  have lower := (div_le_iff₀ h2).mp (Nat.le_ceil (log q / log 2))
  have upper := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg (log_natCast_nonneg q) h2.le)).le h2.le
  rw [add_mul, div_mul_cancel₀ _ h2.ne'] at upper
  have hl : log q + log 2 ≤ m * log 2 := by unfold m; push_cast; linarith
  refine ⟨m, Nat.succ_pos _, ?_, hl, ?_⟩
  · have h : (2 : ℝ) * q ≤ 2 ^ m := by
      rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity)
        (by positivity), log_pow, add_comm]
      exact hl
    exact_mod_cast h
  · unfold m; push_cast; linarith

/-- A uniform finite inequality. All overheads are bounded by constants
independent of the number of repetitions of the input type. -/
theorem finite_bound (coloring : Colored u c) (rigid : Rigid u)
    (budget : demand u ≤ 3 * width u c) :
    size (Word u) - loss u - 11 * log 2 ≤ (width u c + 4 * log 2) * (rate / log 2) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hr : 0 ≤ rate :=
    (log_natCast_nonneg _).trans (by simpa using maxSize_log 1)
  obtain ⟨m, hm, am, bm, cm⟩ := bits_needed (card_pos (α := Lows u c y))
  obtain ⟨n, hn, an, bn, cn⟩ := bits_needed (fan_pos (c ∘ z ∘ u) low)
  obtain ⟨T, ⟨R⟩, hT⟩ := select u c am an
  have tpos : 0 < T.card := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hT
    exact (card_pos (α := Word u)).not_ge hT
  have : Nonempty T := Finset.card_pos.mp tpos |>.to_subtype
  have : NeZero (fan (c ∘ y ∘ u) low) := ⟨(fan_pos _ _).ne'⟩
  change size (Lows u c y) + _ ≤ _ at bm
  change _ ≤ size (Lows u c y) + _ at cm
  have lb : width u c + 2 * log 2 ≤ (m + n : ℝ) * log 2 := by
    unfold width
    linarith
  have ub : (m + n : ℝ) * log 2 ≤ width u c + 4 * log 2 := by
    unfold width
    linarith
  have payment : size (XLabel u c) + size (YLabel u c) + size (ZLabel u c) ≤
      2 * (m + n : ℝ) * log 2 := by linarith only [label_cost coloring, budget, lb, h2]
  have phy : size T ≤ (m + n : ℝ) * rate := by
    have ht := (R.filling coloring rigid).bound
    change 0 < card (Fin m) + card (Fin n) → _ ≤ 2 * ((card (Fin m) : ℝ) +
      card (Fin n)) * log 2 → size T ≤ ((card (Fin m) : ℝ) + card (Fin n)) * rate at ht
    rw [card_fin, card_fin] at ht
    exact ht (by omega) payment
  have lo : size (Word u) - loss u - 11 * log 2 ≤ size T := by
    have h := log_le_log (by positivity : (0 : ℝ) < card (Word u)) (Nat.cast_le.mpr hT)
    have := fan_pos u yz
    have := fan_pos u xz
    have := fan_pos u xy
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    simp (disch := positivity) only [log_mul, log_pow] at h
    unfold size loss
    rw [Fintype.card_coe]
    push_cast at h
    linarith only [h]
  refine lo.trans <| phy.trans ?_
  convert mul_le_mul_of_nonneg_right ub (div_nonneg hr h2.le) using 1
  field_simp

end F2Corners
