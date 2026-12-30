module

public import Shannon.RankPower
public import Shannon.ParityTail

@[expose] public section

/-!
# Rows from the two directions

In each direction the marked and unmarked arms use the same rank bound.
A round gives two input contacts and ten supporting lines. Each order shares its first inner sum across
its outputs. After any number of rounds the center earns the common
continuation.
-/

namespace Shannon.Axial.Axes
open Tensor Target Tangent

structure Lines where
  p : ℕ
  plus : ℕ
  pa : ℕ
  q : ℕ
  qa : ℕ
  powers : List Power

/-- Each of the five ternary leaves may use a finite power.
An omitted entry uses the common supporting plane. -/
def Lines.term (l : Lines) (b : Book) (i : ℕ) (a c : Price) :=
  match l.powers[i]? with
  | none => terminal b a c
  | some z => power b z a a c

lemma Lines.term_ok (l : Lines) (b : Book) (M : Market) (i : ℕ)
    {a c : Price} {u v : ℝ} (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (l.term b i a c) (Base.terminal M.V u v) := by
  unfold term
  split
  · exact terminal_ok b M ha hc
  · exact power_ok b M _ ha ha hc

structure Round where
  x : ℕ
  y : ℕ
  left : ℕ
  right : ℕ
  p : ℕ × ℕ
  plus : ℕ × ℕ
  q : ℕ × ℕ
  qa : ℕ × ℕ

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
  let z := l.term b 0 (N 8+N 12*v) (N 4)
  let u := N 48+N 40*v+z
  let w := N 32+N 16*v+N 2*z
  let a := N 40+N 20*v+l.term b 1 (N 12+N 14*v) (N 6)
  let t := l.term b 2 (N 2+N 4*v) (N 1)
  let m := N 56+N 32*v+l.term b 3 (N 4+N 8*v) (N 2)
  let c := N 32+N 16*v+l.term b 4 (N 12+N 8*v+t) (N 4+N 2*v)
  ⟨N 8+N 2*v,support b l.p u a,support b l.plus u c,support b l.pa w a,
    support b l.q u m,support b l.q u m,support b l.qa w m,N 1⟩

def arm (x y d a m c e : Price) (i : ℕ) (j : ℕ × ℕ) :=
  support b j.2 (y * support b i (x*a) (m+x*d)) (support b j.1 (x*c) (e+x*d))

def step (s : State) (r : Round) : State :=
  let x := ratio b r.x
  let y := ratio b r.y
  let p := arm b x y s.d s.p s.qa s.qb s.p r.left r.p
  let q := arm b y x s.d s.q s.plus s.pa s.q r.right r.q
  ⟨s.d,p,arm b x y s.d s.p s.qa s.qb s.plus r.left r.plus,p,
    q,q,
    arm b y x s.d s.q s.plus s.pa s.qa r.right r.qa,s.discount*(Y b r.x*Y b r.y)⟩

def finish (init : State) (rs : List Round) :=
  let s := rs.foldl (step b) init
  ((s.p+s.q)*Price.fixed 1 2 + s.d*Price.direct (ref b) 2)*s.discount

def row (i : ℕ) (l : Lines) (rs : List Round) :=
  finish b (initial b i l) rs * (Y b i * Price.inverse (ref b) 3 ^ 6)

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
    Configuration V (h/(x.y*y.y)) (Step.price V x.v y.v p) := by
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

lemma close (H : Configuration V h p) : (p 1+p 4)/2+p 0*tail V ≤ h := by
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
  discount : M.Valid b w.discount (cost/h)

set_option maxHeartbeats 1400000 in
lemma begin_row (i : ℕ) (l : Lines) {cost : ℝ}
    (hc : 0 < cost) (hf : Fit M.V cost (Base.quoteAt M.V false (M.t i).v)) :
    Sound b M cost (initial b i l) cost (Base.quoteAt M.V false (M.t i).v) := by
  have v := M.vratio b i
  have h₂ := M.two b
  have h₄ := M.num b (by decide : 0 < 4)
  have h₆ := M.num b (by decide : 0 < 6)
  have h₈ := M.num b (by decide : 0 < 8)
  have h₁₂ := M.num b (by decide : 0 < 12)
  have h₁₄ := M.num b (by decide : 0 < 14)
  have h₁₆ := M.num b (by decide : 0 < 16)
  have h₂₀ := M.num b (by decide : 0 < 20)
  have h₃₂ := M.num b (by decide : 0 < 32)
  have h₄₀ := M.num b (by decide : 0 < 40)
  have h₄₈ := M.num b (by decide : 0 < 48)
  have h₅₆ := M.num b (by decide : 0 < 56)
  norm_num only [Nat.cast_ofNat] at h₄ h₆ h₈ h₁₂ h₁₄ h₁₆
  norm_num only [Nat.cast_ofNat] at h₂₀ h₃₂ h₄₀ h₄₈ h₅₆
  have z := l.term_ok b M 0 (h₈.add (h₁₂.mul v)) h₄
  have u := (h₄₈.add (h₄₀.mul v)).add z
  have w := (h₃₂.add (h₁₆.mul v)).add (h₂.mul z)
  have a := (h₄₀.add (h₂₀.mul v)).add (l.term_ok b M 1 (h₁₂.add (h₁₄.mul v)) h₆)
  have t := l.term_ok b M 2 (h₂.add (h₄.mul v)) (M.one b)
  have m := (h₅₆.add (h₃₂.mul v)).add (l.term_ok b M 3 (h₄.add (h₈.mul v)) h₂)
  have c := (h₃₂.add (h₁₆.mul v)).add
    (l.term_ok b M 4 ((h₁₂.add (h₈.mul v)).add t) (h₄.add (h₂.mul v)))
  have k : M.Valid b (N 1) (cost/cost) := by rw [div_self hc.ne']; exact M.one b
  exact ⟨.finite hf,h₈.add (h₂.mul v),u.support a l.p,u.support c l.plus,w.support a l.pa,
    u.support m l.q,u.support m l.q,w.support m l.qa,hc,k⟩

private lemma arm_ok {x y d a m c e : Price} {x' y' d' a' m' c' e' : ℝ}
    (hx : M.Valid b x x') (hy : M.Valid b y y') (hd : M.Valid b d d')
    (ha : M.Valid b a a') (hm : M.Valid b m m') (hc : M.Valid b c c')
    (he : M.Valid b e e') (i : ℕ) (j : ℕ × ℕ) :
    M.Valid b (arm b x y d a m c e i j) (Step.arm M.V x' y' d' a' m' c' e') :=
  (hy.mul ((hx.mul ha).support (hm.add (hx.mul hd)) i)).support
    ((hx.mul hc).support (he.add (hx.mul hd)) j.1) j.2

lemma next {cost s h p} (H : Sound b M cost s h p) (r : Round) :
    Sound b M cost (step b s r) (h/((M.t r.x).y*(M.t r.y).y))
      (Step.price M.V (M.t r.x).v (M.t r.y).v p) := by
  have x := M.vratio b r.x
  have y := M.vratio b r.y
  have w := arm_ok b M x y H.center H.first H.last H.more H.first r.left r.p
  have q := arm_ok b M y x H.center H.second H.extra H.other H.second r.right r.q
  refine ⟨H.fit.step _ _,H.center,w,
    arm_ok b M x y H.center H.first H.last H.more H.extra r.left r.plus,w,
    q,q,
    arm_ok b M y x H.center H.second H.extra H.other H.last r.right r.qa,
    div_pos H.positive (mul_pos (M.t _).yp (M.t _).yp),?_⟩
  rw [div_div_eq_mul_div, mul_div_right_comm]
  exact H.discount.mul ((M.y b r.x).mul (M.y b r.y))

theorem finish_ok {init : State} (rs : List Round) {cost h₀ : ℝ} {q : Role → ℝ}
    (H₀ : Sound b M cost init h₀ q) :
    M.Valid b (finish b init rs) cost := by
  have run (s h p) (H : Sound b M cost s h p) :
      ∃ a q, Sound b M cost (rs.foldl (step b) s) a q := by
    induction rs generalizing s h p with
    | nil => exact ⟨_,_,H⟩
    | cons x xs ih => exact ih _ _ _ (next b M H x)
  obtain ⟨h,p,H⟩ := run _ _ _ H₀
  have t := (H.first.add H.second).mul (M.fixed b (by decide : 0 < 1) (by decide : 0 < 2))
  rw [Nat.cast_one,Nat.cast_ofNat,mul_one_div] at t
  apply ((t.add (H.center.mul (M.continuation b))).mul H.discount).mono
  exact (mul_le_mul_of_nonneg_right H.fit.close H.discount.pos.le).trans_eq
    (mul_div_cancel₀ _ H.positive.ne')

theorem pay {a : Price} (i : ℕ)
    (ha : M.Valid b a (capacity C3 ^ 6 / (M.t i).y)) :
    M.Valid b (a * (Y b i * Price.inverse (ref b) 3 ^ 6)) 1 := by
  have g := (M.gamma b).pos
  apply (ha.mul ((M.y b i).mul ((M.gammaInv b).pow 6))).mono
  have hy := (M.t i).yp
  exact le_of_eq (by field_simp)

theorem valid (i : ℕ) (l : Lines) (rs : List Round) :
    M.Valid b (row b i l rs) 1 :=
  pay b M i (finish_ok b M rs (begin_row b M i l (div_pos (pow_pos (M.gamma b).pos _)
    (M.t i).yp) (start M.V _)))

end Shannon.Axial.Axes
