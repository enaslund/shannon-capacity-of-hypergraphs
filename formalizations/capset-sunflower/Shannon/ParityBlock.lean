module

public import Shannon.ParityLimit

@[expose] public section

/-!
# The limiting ordered comparison

At level l we have l blocks of n ordered sites each. A `Claim` records
the normalized price as n grows. At level zero it also provides the
finite comparison that starts the induction.

Dividing by the cost of the next block replaces the two eigenvalues
in the limit by 1 and q². Keeping both outputs is essential because a
later position may use either parity class.
-/

noncomputable section
namespace Shannon.Parity
open Tensor Filter
open scoped Topology

variable {T : Graph}

structure Claim (V : Global T) (D : Board) (w : ℕ) (B : Block) (J : Mask)
    (k : Digit) (l : ℕ) (a : ℝ) : Prop where
  small : ∀ i ∈ J, i < w
  pos : 0 < a
  base : l = 0 → Price V D J k a
  limit : ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 (a / B.q ^ l)) ∧
    ∀ᶠ n in atTop, Price V (pad w D (B.ratio V n)) (span w J (l * n)) k (f n)

section
variable {V : Global T} {D : Board} {J : Mask} {w : ℕ} {B : Block} {k : Digit} {a : ℝ}

lemma Claim.start (hw : ∀ i ∈ J, i < w) (h : Price V D J k a) :
    Claim V D w B J k 0 a := by
  refine ⟨hw, h.pos, fun _ => h, fun _ => a, by simp, ?_⟩
  refine Eventually.of_forall fun n => ?_
  simpa only [zero_mul, span_zero, old_price hw] using h

end

variable (V : Global T)

def nextX (q c a b : ℝ) := (1 + q ^ 2) / 2 * a + (1 - q ^ 2) / 2 * (b + c * width V)
def nextY (q c a b : ℝ) :=
  (1 - q ^ 2) / 2 * a + (1 + q ^ 2) / 2 * b + (1 - q) ^ 2 / 2 * (c * width V)

variable {V} {B : Block} {D : Board} {J : Mask} {w l : ℕ} {a b : ℝ}

theorem Claim.block (X : Claim V D w B J 1 l a) (Y : Claim V D w B J 2 l b) :
    Claim V D w B J 1 (l + 1) (nextX V B.q (B.q ^ l) a b) ∧
    Claim V D w B J 2 (l + 1) (nextY V B.q (B.q ^ l) a b) := by
  obtain ⟨f, hf, F⟩ := X.limit
  obtain ⟨g, hg, G⟩ := Y.limit
  let t := fun n => (1 + B.step n) ^ n
  let u := fun n => (1 - B.step n) ^ n
  let x := fun n => flowX V (t n) (u n) (f n) (g n)
  let y := fun n => flowY V (t n) (u n) (f n) (g n)
  have h : ∀ᶠ n in atTop,
      Price V (pad w D (B.ratio V n)) (span w J ((l + 1) * n)) 1 (x n) ∧
      Price V (pad w D (B.ratio V n)) (span w J ((l + 1) * n)) 2 (y n) := by
    filter_upwards [F, G, eventually_gt_atTop 0] with n hn hm hp
    rw [Nat.succ_mul]
    exact iterate X.small (B.step_pos hp) hn hm n
  have hs := ((B.plus.add B.minus).div_const 2)
  have hd := ((B.plus.sub B.minus).div_const 2)
  have ha := X.pos
  have hb := Y.pos
  have ho := width_pos V
  have hp := B.pos
  have hl : 0 < 1 - B.q ^ 2 := sub_pos.mpr (pow_lt_one₀ hp.le B.lt (by decide))
  constructor
  · refine ⟨X.small, by unfold nextX; positivity, by simp, x, ?_, h.mono fun _ hn => hn.1⟩
    convert (hs.mul hf).add (hd.mul (hg.add_const (width V))) using 2 <;> try rfl
    unfold nextX
    rw [pow_succ]
    field_simp
    ring
  · refine ⟨X.small, by unfold nextY; positivity, by simp, y, ?_, h.mono fun _ hn => hn.2⟩
    convert ((hd.mul hf).add (hs.mul hg)).add ((hs.sub_const 1).mul_const
      (width V)) using 2 <;> try rfl
    unfold nextY
    rw [pow_succ]
    field_simp
    ring

/-- Consecutive blocks multiply the discounts. This allows different
orders of the finite pivots at a common total number of blocks. -/
theorem Claim.blocks (X : Claim V D w B J 1 l a) (Y : Claim V D w B J 2 l b) (n : ℕ) :
    Claim V D w B J 1 (l + n) (nextX V (B.q ^ n) (B.q ^ l) a b) ∧
    Claim V D w B J 2 (l + n) (nextY V (B.q ^ n) (B.q ^ l) a b) := by
  induction n with
  | zero =>
    rw [pow_zero, show nextX V 1 (B.q ^ l) a b = a by unfold nextX; ring,
      show nextY V 1 (B.q ^ l) a b = b by unfold nextY; ring]
    exact ⟨X, Y⟩
  | succ n ih =>
    convert ih.1.block ih.2 using 2 <;>
      simp only [nextX, nextY, pow_succ, pow_add] <;> ring

end Shannon.Parity

/-!
## Interleaving single positions and limiting blocks

A finite comparison can be used after any number of blocks.
Its vector of weights is linear in the two input prices and
the remaining normalized mass of the empty mask.
-/

namespace Shannon.Parity.Claim
open Tensor Target Filter
open scoped Topology

variable {T : Graph} {V : Global T} {D : Board} {J : Mask} {w l j : ℕ}
  {B : Block} {a b : ℝ}

private lemma transfer {ι : Type} [Fintype ι] [Nonempty ι] (M : Model ι)
    (F : ℝ → ℝ → ℝ → ι → ℝ) {k : Digit}
    (hj : j ∉ J) (hw : j < w) (X : Claim V D w B J 1 l a) (Y : Claim V D w B J 2 l b)
    (pos : ∀ {x y c}, 0 < x → 0 < y → 0 < c → ∀ i, 0 < F x y c i)
    (scale : ∀ i x y c, 0 < c → F x y c i = c * F (x / c) (y / c) 1 i)
    (cont : ∀ i, Continuous (fun p : ℝ × ℝ => F p.1 p.2 1 i))
    (step : ∀ {E : Board} {I : Mask} {x y}, E j = D j → j ∉ I →
       Price V E I 1 x → Price V E I 2 y → Price V E (insert j I) k (M.price V (F x y 1))) :
    Claim V D w B (insert j J) k l (M.price V (F a b (B.q ^ l))) := by
  have hp := pow_pos B.pos l
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  refine ⟨by simpa [hw] using X.small,
    (pos X.pos Y.pos hp i).trans_le (M.lower V _ i), ?_, ?_⟩
  · intro e
    rw [e, pow_zero]
    exact step rfl hj (X.base e) (Y.base e)
  obtain ⟨f, hf, H⟩ := X.limit
  obtain ⟨g, hg, G⟩ := Y.limit
  refine ⟨fun n => M.price V (F (f n) (g n) 1), ?_, ?_⟩
  · have he : F a b (B.q ^ l) = fun i => B.q ^ l * F (a / B.q ^ l) (b / B.q ^ l) 1 i :=
      funext fun i => scale i _ _ _ hp
    rw [he, M.scale V _ hp.le, mul_div_cancel_left₀ _ hp.ne']
    apply M.tendsto_price
    · filter_upwards [H, G] with n hn hm i
      exact (pos hn.pos hm.pos one_pos i).le
    · intro i
      exact ((cont i).tendsto _).comp (hf.prodMk_nhds hg)
  · filter_upwards [H, G] with n hn hm
    rw [show span w (insert j J) (l * n) = insert j (span w J (l * n)) by
      simp only [span, Finset.insert_union]]
    apply step (ite_eq_left hw) _ hn hm
    simp [span, hj, not_le.mpr hw]

theorem odd (hj : j ∉ J) (hw : j < w)
    (X : Claim V D w B J 1 l a) (Y : Claim V D w B J 2 l b) :
    Claim V D w B (insert j J) 1 l (S V ((D j).total * b) (a + (D j).total * B.q ^ l)) := by
  have := (D j).positive
  apply transfer ordered (fun x y c => ![(D j).total * y, x + (D j).total * c]) hj hw X Y
  · intro x y c hx hy hc i
    fin_cases i <;> simp <;> positivity
  · intro i x y c hc
    fin_cases i <;> simp <;> field_simp
  · intro i
    fin_cases i <;> simp <;> fun_prop
  · intro E I x y e h X Y
    simpa only [e, mul_one, S] using odd_step h X Y

theorem even (hj : j ∉ J) (hw : j < w)
    (X : Claim V D w B J 1 l a) (Y : Claim V D w B J 2 l b) :
    Claim V D w B (insert j J) 2 l (S V ((D j).total * a) b) := by
  have := (D j).positive
  apply transfer ordered (fun x y _ => ![(D j).total * x, y]) hj hw X Y
  · intro x y c hx hy hc i
    fin_cases i <;> simp <;> positivity
  · intro i x y c hc
    fin_cases i <;> simp <;> field_simp
  · intro i
    fin_cases i <;> simp <;> fun_prop
  · intro E I x y e h X Y
    simpa only [e, S] using even_step h X Y

theorem trit (hj : j ∉ J) (hw : j < w) (ht : (D j).trit)
    (X : Claim V D w B J 1 l a) (Y : Claim V D w B J 2 l b) :
    Claim V D w B (insert j J) 2 l (K V ((D j).weight * a) ((D j).weight * a) b) := by
  have := (D j).pos
  apply transfer ternary (fun x y _ => ![(D j).weight * x, (D j).weight * x, y]) hj hw X Y
  · intro x y c hx hy hc i
    fin_cases i <;> simp <;> positivity
  · intro i x y c hc
    fin_cases i <;> simp <;> field_simp
  · intro i
    fin_cases i <;> simp <;> fun_prop
  · intro E I x y e h X Y
    simpa only [e, K] using trit_step h (show (E j).trit by rwa [e]) X Y

end Shannon.Parity.Claim
