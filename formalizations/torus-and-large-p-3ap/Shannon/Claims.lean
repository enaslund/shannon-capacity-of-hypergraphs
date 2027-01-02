module

public import Shannon.Stages
public import Shannon.PricesReady

@[expose] public section

/-!
# The simultaneous comparison

We test lower prices for all inputs at once, including restrictions
on the next letter. The restriction is specified by the length
removed from the bottom of a short interval. A short interval is one
whose length does not exceed one.
-/

namespace Shannon.Row
noncomputable section
open Set MeasureTheory Alphabet Filter Topology Shannon.Tree

namespace Law
variable (p : Law)

def short (x : ℝ) := -0.5 < x ∧ p.L x ≤ 1
def allowance (x : ℝ) := p.L x-3*p.D
def lost (q w : ℝ) := max 0 (p.L q-w)
def firstFee (x r : ℝ) := p.fee x (p.b x-r)
def below (x l : ℝ) := band (p.A x+l) (p.b x)

@[fun_prop] lemma cont_allowance : Continuous p.allowance := by unfold allowance; fun_prop
@[fun_prop] lemma cont_fee (x) : Continuous (p.firstFee x) := by unfold firstFee fee; fun_prop
@[fun_prop] lemma cont_Φ (x) : Continuous (p.Φ x) := by unfold Φ; fun_prop
@[fun_prop] lemma cont_lost (x) : Continuous fun q => p.lost q (p.Φ x q) := by
  unfold lost; fun_prop

lemma below_width (x l) : p.below x l = band (p.b x-(p.L x-l)) (p.b x) := by
  unfold below L; congr 1; ring

lemma below_mono {x y l t : ℝ} (h : x ≤ y) (hl : p.A y+t ≤ p.A x+l) :
    p.below x l ⊆ p.below y t := by
  rintro _ ⟨r,hr,e⟩
  exact ⟨_,⟨hl.trans_lt hr.1,hr.2.trans_le (p.b_mono h)⟩,e⟩

end Law

structure Bid (p : Law) where
  c : ℝ
  ε : ℝ
  main : ℝ → ℝ
  extra : ℝ → ℝ
  aux : ℝ → ℝ
  debit : ℝ → ℝ → ℝ
  cp : 0 < c
  ep : 0 < ε
  mc : Continuous main
  ac : Continuous aux
  dc : Continuous (Function.uncurry debit)
  mp : ∀ x, 0 ≤ main x
  xp : ∀ x, 0 ≤ extra x
  ap : ∀ x, 0 ≤ aux x
  persists : ∀ x, ∀ᶠ y in 𝓝[<] x, extra x ≤ extra y
  base : ∀ x, debit x 0 = 0

namespace Bid

variable {p : Law} (B : Bid p)

def request (x : ℝ) := B.main x+B.extra x
def cost (x l : ℝ) := B.request x-B.debit x l
def toll (x r : ℝ) := B.debit r (p.lost r (p.Φ x r))
def charged (x r : ℝ) := B.aux (p.firstFee x r)*B.main r

@[fun_prop] lemma cont_debit {X : Type} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => B.debit (f x) (g x)) :=
  B.dc.comp (hf.prodMk hg)
@[fun_prop] lemma cont_toll (x) : Continuous (B.toll x) :=
  B.cont_debit continuous_id (p.cont_lost x)
@[fun_prop] lemma cont_charged (x) : Continuous (B.charged x) :=
  (B.ac.comp (p.cont_fee x)).mul B.mc

lemma req_main (x) : B.main x ≤ B.request x := le_add_of_nonneg_right (B.xp x)
lemma req_pos (x) : 0 ≤ B.request x := (B.mp _).trans (B.req_main _)

lemma cost_width (x w) (h : p.L x ≤ w) :
    B.cost x (p.lost x w) = B.request x := by
  rw [cost,Law.lost,max_eq_left (sub_nonpos.mpr h),B.base,sub_zero]

variable [regime : Policy] (V : Prices) (H F : Family)

/-- Assumptions on the valuation and the two families at this stage. -/
structure Context : Prop where
  upper : 2*V.val full ≤ B.c
  aux_safe : Safe H
  aux_mono : Monotone H
  safe : Safe F
  fixed : F = p.step p H H F
  funded : ∀ y, -0.5 < y → B.aux y ≤ cash V H y

/-- A fraction of the proposed prices is already paid. -/
structure Backed (a : ℝ) : Prop where
  ordinary : ∀ x, -0.5 < x → a*B.request x ≤ cash V F x
  limited : ∀ x, p.short x → ∀ l ∈ Ico 0 (p.allowance x),
    a*B.cost x l ≤ p.price V F x (p.L x-l)

/-- In the improvement step the input is fixed. Only after improving
the estimate do we take the limit from smaller inputs. -/
structure Improvement (a : ℝ) : Prop where
  ordinary : ∀ x, -0.5 < x → a*(B.request x+B.ε) ≤ quote V (F x)
  limited : ∀ x, p.short x → ∀ l ∈ Ico 0 (p.allowance x),
    a*(B.cost x l+B.ε) ≤ quote V (F x ∩ head ⁻¹' p.below x l)

variable {B V F H} {a x l w : ℝ}

lemma Context.mono (h : B.Context V H F) : Monotone F := by
  rw [h.fixed]; exact Law.input_mono _ _ _ _ _

lemma Backed.cut (h : B.Backed V F a) (d : B.Context V H F)
    (hx : p.short x) (hw : 3*p.D < w) :
    a*B.cost x (p.lost x w) ≤ p.price V F x w := by
  rcases le_total (p.L x) w with h'|h'
  · rw [B.cost_width _ _ h',Law.price_of_full _ _ _ _ _ _ d.fixed h']
    exact h.ordinary _ hx.1
  have he : p.lost x w = p.L x-w := max_eq_right (by linarith)
  rw [he]
  simpa using h.limited _ hx (p.L x-w) ⟨by linarith,by unfold Law.allowance; linarith⟩

lemma Backed.plain (h : B.Backed V F a) (ha : 0 ≤ a) (hx : -0.5 < x) :
    a*B.main x ≤ cash V F x :=
  (mul_le_mul_of_nonneg_left (B.req_main _) ha).trans (h.ordinary _ hx)

lemma Context.paid (h : B.Context V H F) {r} (hr : -0.5 < p.firstFee x r) :
    Offer V (B.aux (p.firstFee x r)) (p.strict H x r) :=
  Law.strict_paid V (h.funded _ hr)

end Bid
end
end Shannon.Row
