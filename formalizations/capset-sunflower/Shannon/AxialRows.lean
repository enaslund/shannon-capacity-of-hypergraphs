module

public import Shannon.PairPrice
public import Shannon.ParityShift

@[expose] public section

/-!
# Rows from the two directions

In each direction the marked and unmarked arms use the same rank bound.
A round specifies two input contacts and ten supporting lines. The
outputs for each order share the first inner sum. After the last round
we apply the common continuation bound at the center.
-/

namespace Shannon.Axial.Axes
open Tensor Target Tangent

structure Lines where
  p : ℕ
  plus : ℕ
  pa : ℕ
  q : ℕ
  qa : ℕ
  powers : Fin 5 → Power

/-- One power estimate for each of the five ternary leaves. -/
def Lines.term (l : Lines) (b : Book) (i : Fin 5) (a c : Price) := power b (l.powers i) a c

lemma Lines.term_ok (l : Lines) (b : Book) (M : Market) (i : Fin 5)
    {a c : Price} {u v : ℝ} (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (l.term b i a c) (Base.terminal M.V u v) :=
  power_ok b M (l.powers i) ha hc

structure Round where
  x : ℕ
  y : ℕ
  left : ℕ
  right : ℕ
  p : ℕ × ℕ
  plus : ℕ × ℕ
  q : ℕ × ℕ
  qa : ℕ × ℕ

/-- Use the input contacts themselves for every supporting line, reversing
their order on the other arm. -/
def Round.reuse (i j : ℕ) : Round :=
  ⟨i, j, i, j, (i, j), (i, j), (j, i), (j, i)⟩

structure State where
  d : Price
  p : Price
  plus : Price
  pa : Price
  q : Price
  qb : Price
  qa : Price
  discount : Price

variable (b : Book)

def initial (i : ℕ) (l : Lines) : State :=
  let v := ratio b i
  let z := l.term b 0 (N 8 + N 12 * v) (N 4)
  let u := N 48 + N 40 * v + z
  let w := N 32 + N 16 * v + N 2 * z
  let a := N 40 + N 20 * v + l.term b 1 (N 12 + N 14 * v) (N 6)
  let t := l.term b 2 (N 2 + N 4 * v) (N 1)
  let m := N 56 + N 32 * v + l.term b 3 (N 4 + N 8 * v) (N 2)
  let c := N 32 + N 16 * v + l.term b 4 (N 12 + N 8 * v + t) (N 4 + N 2 * v)
  ⟨N 8 + N 2 * v, support b l.p u a, support b l.plus u c, support b l.pa w a,
    support b l.q u m, support b l.q u m, support b l.qa w m, N 1⟩

def arm (x y d a m c e : Price) (i : ℕ) (j : ℕ × ℕ) :=
  support b j.2 (y * support b i (x * a) (m + x * d)) (support b j.1 (x * c) (e + x * d))

def step (s : State) (r : Round) : State :=
  let x := ratio b r.x
  let y := ratio b r.y
  let p := arm b x y s.d s.p s.qa s.qb s.p r.left r.p
  let q := arm b y x s.d s.q s.plus s.pa s.q r.right r.q
  ⟨s.d, p, arm b x y s.d s.p s.qa s.qb s.plus r.left r.plus, p,
    q, q,
    arm b y x s.d s.q s.plus s.pa s.qa r.right r.qa, s.discount * (Y b r.x * Y b r.y)⟩

def finish (init : State) (rs : List Round) :=
  let s := rs.foldl (step b) init
  ((s.p + s.q) * Price.fixed 1 2 + s.d * b.direct 2) * s.discount

variable (M : Market)

/-- Both the finite configuration and its limiting parity version
obey the same update and terminal rules. -/
inductive Configuration (V : Global cap) : ℝ → (Role → ℝ) → Prop
  | finite {h p} (f : Fit V h p) : Configuration V h p
  | limit {c h p q u} (f : Parity.Shift.Active V c h p q u) :
      Configuration V h (Parity.Shift.arms c p q u)

namespace Configuration

variable {V : Global cap} {h : ℝ} {p : Role → ℝ}

lemma step (H : Configuration V h p) (x y : Contact V) :
    Configuration V (h / (x.y * y.y)) (Step.price V x.v y.v p) := by
  cases H with
  | finite f => exact finite (f.step x y)
  | @limit c h p q u t =>
    have e : Step.price V x.v y.v (Parity.Shift.arms c p q u) =
        Parity.Shift.arms c (Step.arm V x.v y.v c p u q p)
          (Step.arm V y.v x.v c q p p q) (Step.arm V y.v x.v c q p p u) := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact limit (t.step x y)

lemma close (H : Configuration V h p) : (p 1 + p 4) / 2 + p 0 * tail V ≤ h := by
  cases H with
  | finite f => exact f.close
  | limit f => exact f.close

end Configuration

structure Sound (cost : ℝ) (w : State) (h : ℝ) (p : Role → ℝ) : Prop where
  fit : Configuration M.V h p
  center : M.Valid b w.d (p 0)
  first : M.Valid b w.p (p 1)
  extra : M.Valid b w.plus (p 2)
  other : M.Valid b w.pa (p 3)
  second : M.Valid b w.q (p 4)
  more : M.Valid b w.qb (p 6)
  last : M.Valid b w.qa (p 5)
  positive : 0 < h
  discount : M.Valid b w.discount (cost / h)

lemma begin_row (i : ℕ) (l : Lines) {cost : ℝ}
    (hc : 0 < cost) (hf : Fit M.V cost (Base.prices M.V (M.t i).v)) :
    Sound b M cost (initial b i l) cost (Base.prices M.V (M.t i).v) := by
  have num := M.literal b
  have v := M.vratio b i
  have h₂ := M.two b
  have z := l.term_ok b M 0 ((num 8).add ((num 12).mul v)) (num 4)
  have u := ((num 48).add ((num 40).mul v)).add z
  have w := ((num 32).add ((num 16).mul v)).add (h₂.mul z)
  have a := ((num 40).add ((num 20).mul v)).add
    (l.term_ok b M 1 ((num 12).add ((num 14).mul v)) (num 6))
  have t := l.term_ok b M 2 (h₂.add ((num 4).mul v)) (M.one b)
  have m := ((num 56).add ((num 32).mul v)).add (l.term_ok b M 3 ((num 4).add ((num 8).mul v)) h₂)
  have c := ((num 32).add ((num 16).mul v)).add
    (l.term_ok b M 4 (((num 12).add ((num 8).mul v)).add t) ((num 4).add (h₂.mul v)))
  exact ⟨.finite hf, (num 8).add (h₂.mul v), u.support a l.p, u.support c l.plus, w.support a l.pa,
    u.support m l.q, u.support m l.q, w.support m l.qa, hc, M.unitRatio b hc⟩

private lemma arm_ok {x y d a m c e : Price} {x' y' d' a' m' c' e' : ℝ}
    (hx : M.Valid b x x') (hy : M.Valid b y y') (hd : M.Valid b d d')
    (ha : M.Valid b a a') (hm : M.Valid b m m') (hc : M.Valid b c c')
    (he : M.Valid b e e') (i : ℕ) (j : ℕ × ℕ) :
    M.Valid b (arm b x y d a m c e i j) (Step.arm M.V x' y' d' a' m' c' e') :=
  (hy.mul ((hx.mul ha).support (hm.add (hx.mul hd)) i)).support
    ((hx.mul hc).support (he.add (hx.mul hd)) j.1) j.2

lemma next {cost s h p} (H : Sound b M cost s h p) (r : Round) :
    Sound b M cost (step b s r) (h / ((M.t r.x).y * (M.t r.y).y))
      (Step.price M.V (M.t r.x).v (M.t r.y).v p) := by
  have x := M.vratio b r.x
  have y := M.vratio b r.y
  have w := arm_ok b M x y H.center H.first H.last H.more H.first r.left r.p
  have q := arm_ok b M y x H.center H.second H.extra H.other H.second r.right r.q
  refine ⟨H.fit.step _ _, H.center, w,
    arm_ok b M x y H.center H.first H.last H.more H.extra r.left r.plus, w,
    q, q,
    arm_ok b M y x H.center H.second H.extra H.other H.last r.right r.qa,
    div_pos H.positive (mul_pos (M.t _).yp (M.t _).yp), ?_⟩
  rw [div_div_eq_mul_div, mul_div_right_comm]
  exact H.discount.mul ((M.y b r.x).mul (M.y b r.y))

theorem finish_ok {init : State} (rs : List Round) {cost h₀ : ℝ} {q : Role → ℝ}
    (H₀ : Sound b M cost init h₀ q) :
    M.Valid b (finish b init rs) cost := by
  have run (s h p) (H : Sound b M cost s h p) :
      ∃ a q, Sound b M cost (rs.foldl (step b) s) a q := by
    induction rs generalizing s h p with
    | nil => exact ⟨_, _, H⟩
    | cons x xs ih => exact ih _ _ _ (next b M H x)
  obtain ⟨h, p, H⟩ := run _ _ _ H₀
  have t := (H.first.add H.second).mul (M.rational b 1 2)
  rw [Nat.cast_one, Nat.cast_ofNat, mul_one_div] at t
  apply ((t.add (H.center.mul (M.continuation b))).mul H.discount).mono
  exact (mul_le_mul_of_nonneg_right H.fit.close H.discount.pos.le).trans_eq
    (mul_div_cancel₀ _ H.positive.ne')

theorem pay {a : Price} (i : ℕ)
    (ha : M.Valid b a (capacity C3 ^ 6 / (M.t i).y)) :
    M.Valid b (a * (Y b i * b.inverse 3 ^ 6)) 1 := by
  have g := (M.gamma b).pos
  apply (ha.mul ((M.y b i).mul ((M.gammaInv b).pow 6))).mono
  have hy := (M.t i).yp
  exact le_of_eq (by field_simp)

end Shannon.Axial.Axes
