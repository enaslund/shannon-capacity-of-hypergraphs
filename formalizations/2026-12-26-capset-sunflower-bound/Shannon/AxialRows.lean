module

public import Shannon.AxialPrices

@[expose] public section

/-!
# Rows from the two directions

The initial prices use five products. Each specifies a supporting line
and an integer reference for its root. A round gives two input contacts
and ten supporting lines. Each order shares its first inner sum across
its outputs. After any number of rounds the center earns the common
continuation.
-/

namespace Shannon.Axial.Axes
open Tensor Target Tangent

structure Roots where
  ordinary : ℕ × ℕ
  first : ℕ × ℕ
  inner : ℕ × ℕ
  second : ℕ × ℕ
  outer : ℕ × ℕ

structure Lines where
  p : ℕ
  plus : ℕ
  pa : ℕ
  q : ℕ
  qa : ℕ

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
  qa : Price
  discount : Price

variable (b : Book)

def fraction :=
  Price.fixed 7850106 1000000000 +
  Price.fixed 29199776 1000000000 * Price.direct (ref b) 1 +
  Price.fixed 91805006 1000000000 * Price.direct (ref b) 4

def terminal (n : ℕ) (r : ℕ × ℕ) (a c : Price) :=
  let heavy := a+a
  Price.root n r.2 heavy (Price.direct (ref b) 3 * Price.fixed 1 3 *
    support b r.1 (fraction b * (N (n+1) * c)) heavy)

def initial (i : ℕ) (r : Roots) (l : Lines) : State :=
  let v := ratio b i
  let z := terminal b 148 r.ordinary (N 8+N 12*v) (N 4)
  let u := N 48+N 40*v+z
  let w := N 32+N 16*v+N 2*z
  let a := N 40+N 20*v+terminal b 123 r.first (N 12+N 14*v) (N 6)
  let t := terminal b 185 r.inner (N 2+N 4*v) (N 1)
  let m := N 56+N 32*v+terminal b 185 r.second (N 4+N 8*v) (N 2)
  let c := N 32+N 16*v+terminal b 111 r.outer (N 12+N 8*v+t) (N 4+N 2*v)
  ⟨N 8+N 2*v,support b l.p u a,support b l.plus u c,support b l.pa w a,
    support b l.q u m,support b l.qa w m,Y b i * Price.inverse (ref b) 3 ^ 6⟩

def arm (x y d a m c e : Price) (i : ℕ) (j : ℕ × ℕ) :=
  support b j.2 (y * support b i (x*a) (m+x*d)) (support b j.1 (x*c) (e+x*d))

def step (s : State) (r : Round) : State :=
  let x := ratio b r.x
  let y := ratio b r.y
  let p := arm b x y s.d s.p s.qa s.q s.p r.left r.p
  ⟨s.d,p,arm b x y s.d s.p s.qa s.q s.plus r.left r.plus,p,
    arm b y x s.d s.q s.plus s.pa s.q r.right r.q,
    arm b y x s.d s.q s.plus s.pa s.qa r.right r.qa,s.discount*(Y b r.x*Y b r.y)⟩

def row (i : ℕ) (r : Roots) (l : Lines) (rs : List Round) :=
  let s := rs.foldl (step b) (initial b i r l)
  ((s.p+s.q)*Price.fixed 1 2 + s.d*Price.direct (ref b) 2)*s.discount

variable (M : Market)

private lemma fraction_ok :
    M.Valid b (fraction b) (retained (gateValue M.V M.q) (rate M.V)) := by
  have h := ((M.fixed b (by decide : 0 < 7850106) (by decide : 0 < 1000000000)).add
    ((M.fixed b (by decide : 0 < 29199776) (by decide : 0 < 1000000000)).mul
      (M.coeff b))).add
    ((M.fixed b (by decide : 0 < 91805006) (by decide : 0 < 1000000000)).mul
      (M.firstGate b))
  unfold fraction retained
  convert h using 1
  norm_num

private lemma terminal_ok (n : ℕ) (r : ℕ × ℕ) {a c : Price} {u v : ℝ}
    (ha : M.Valid b a u) (hc : M.Valid b c v) :
    M.Valid b (terminal b n r a c) (Base.terminal M.V u v) := by
  have hn := M.num b (Nat.succ_pos n)
  have line := ((fraction_ok b M).mul (hn.mul hc)).support (ha.add ha) r.1
  have h := ((M.gamma b).mul (M.fixed b (by decide : 0 < 1) (by decide : 0 < 3))).mul line
  rw [Nat.cast_one,Nat.cast_ofNat,mul_one_div] at h
  exact Price.Valid.root (M.bounded b) r.2 (ha.add ha) h (Base.terminal_pos M.V ha.pos)
    (Axial.terminal M.V (by linarith [M.lo]) M.hi M.point n ha.pos.le ha.pos.le
      (add_pos ha.pos ha.pos) hc.pos)

private structure Sound (w : State) (h : ℝ) (p : Role → ℝ) : Prop where
  fit : Fit M.V h p
  center : M.Valid b w.d (p 0)
  first : M.Valid b w.p (p 1)
  extra : M.Valid b w.plus (p 2)
  other : M.Valid b w.pa (p 3)
  second : M.Valid b w.q (p 4)
  last : M.Valid b w.qa (p 5)
  discount : M.Valid b w.discount h⁻¹

set_option maxHeartbeats 1400000 in
private lemma begin_row (i : ℕ) (r : Roots) (l : Lines) :
    Sound b M (initial b i r l) (capacity C3 ^ 6 / (M.t i).y)
      (Base.prices M.V (M.t i).v) := by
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
  have z := terminal_ok b M 148 r.ordinary (h₈.add (h₁₂.mul v)) h₄
  have u := (h₄₈.add (h₄₀.mul v)).add z
  have w := (h₃₂.add (h₁₆.mul v)).add (h₂.mul z)
  have a := (h₄₀.add (h₂₀.mul v)).add (terminal_ok b M 123 r.first (h₁₂.add (h₁₄.mul v)) h₆)
  have t := terminal_ok b M 185 r.inner (h₂.add (h₄.mul v)) (M.one b)
  have m := (h₅₆.add (h₃₂.mul v)).add (terminal_ok b M 185 r.second (h₄.add (h₈.mul v)) h₂)
  have c := (h₃₂.add (h₁₆.mul v)).add
    (terminal_ok b M 111 r.outer ((h₁₂.add (h₈.mul v)).add t) (h₄.add (h₂.mul v)))
  refine ⟨start M.V _,h₈.add (h₂.mul v),u.support a l.p,u.support c l.plus,
    w.support a l.pa,u.support m l.q,w.support m l.qa,?_⟩
  rw [inv_div,div_eq_mul_inv,← inv_pow]
  exact (M.y b i).mul ((M.gammaInv b).pow 6)

private lemma arm_ok {x y d a m c e : Price} {x' y' d' a' m' c' e' : ℝ}
    (hx : M.Valid b x x') (hy : M.Valid b y y') (hd : M.Valid b d d')
    (ha : M.Valid b a a') (hm : M.Valid b m m') (hc : M.Valid b c c')
    (he : M.Valid b e e') (i : ℕ) (j : ℕ × ℕ) :
    M.Valid b (arm b x y d a m c e i j) (Step.arm M.V x' y' d' a' m' c' e') :=
  (hy.mul ((hx.mul ha).support (hm.add (hx.mul hd)) i)).support
    ((hx.mul hc).support (he.add (hx.mul hd)) j.1) j.2

private lemma next {s h p} (H : Sound b M s h p) (r : Round) :
    Sound b M (step b s r) (h/((M.t r.x).y*(M.t r.y).y))
      (Step.price M.V (M.t r.x).v (M.t r.y).v p) := by
  have x := M.vratio b r.x
  have y := M.vratio b r.y
  have w := arm_ok b M x y H.center H.first H.last H.second H.first r.left r.p
  refine ⟨H.fit.step _ _,H.center,w,
    arm_ok b M x y H.center H.first H.last H.second H.extra r.left r.plus,w,
    arm_ok b M y x H.center H.second H.extra H.other H.second r.right r.q,
    arm_ok b M y x H.center H.second H.extra H.other H.last r.right r.qa,?_⟩
  rw [inv_div,div_eq_inv_mul]
  exact H.discount.mul ((M.y b r.x).mul (M.y b r.y))

theorem valid (i : ℕ) (r : Roots) (l : Lines) (rs : List Round) :
    M.Valid b (row b i r l rs) 1 := by
  have run (s h p) (H : Sound b M s h p) : ∃ a q, Sound b M (rs.foldl (step b) s) a q := by
    induction rs generalizing s h p with
    | nil => exact ⟨_,_,H⟩
    | cons x xs ih => exact ih _ _ _ (next b M H x)
  obtain ⟨h,p,H⟩ := run _ _ _ (begin_row b M i r l)
  have t := (H.first.add H.second).mul (M.fixed b (by decide : 0 < 1) (by decide : 0 < 2))
  rw [Nat.cast_one,Nat.cast_ofNat,mul_one_div] at t
  apply ((t.add (H.center.mul (M.continuation b))).mul H.discount).mono
  rw [← div_eq_mul_inv,div_le_one (inv_pos.mp H.discount.pos)]
  exact H.fit.close

end Shannon.Axial.Axes
