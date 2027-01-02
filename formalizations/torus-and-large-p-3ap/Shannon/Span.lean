module

public import Shannon.Clearing

@[expose] public section

/-!
# Whole intervals of readings

The endpoints themselves do not enter the integral. For each
obligation we check that it is absent on the open interval, or
that the same choice of subtree pays for it at both ends.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory

lemma blend_open {u l r : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hl : l < r) :
    blend u l r ∈ Ioo l r := by
  have ha := mul_pos hu.1 (sub_pos.mpr hl)
  have hb := mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hl)
  unfold blend
  constructor <;> linarith

lemma Stream.segment (G : Stream) {l r : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (hl : l ≤ r)
    (h : ∀ u ∈ Ioo (0:ℝ) 1, l < r → f u ≤ G (blend u l r)) :
    (r-l)*mean f ≤ G.pay l r := by
  rcases hl.eq_or_lt with rfl|hr
  · simp [Stream.pay]
  simpa [mean,show ∀ u, (r-l)*u+l = blend u l r from fun u => by unfold blend; ring,
    show r-l+l=r by ring] using G.substitute (b := l) (sub_pos.mpr hr) zero_le_one
      (hf.intervalIntegrable _ _) (fun u hu => by
        rw [show (r-l)*u+l = blend u l r by unfold blend; ring]
        exact h u hu hr)

namespace Row.Ticket
open Alphabet

variable (K : Ticket) (C : Board) (p : Law) (r l j b c x x' y y' : ℝ)

structure Span : Prop where
  index : j=0 ∨ j=1
  range : 0 ≤ b ∧ c ≤ 2
  cap : j=1 → twice c ≤ p.edge C.τ+12*p.D
  last : twice c ≤ 2+2*C.τ-2*l
  start : (if j=0 then C.l₀ else C.l₁) ≤ b
  stop : twice c ≤ C.u
  minus : C.τ ≤ b ∨ K.test = .minus ∧
    y ≤ p.rebate (flip r) (C.τ-b) ∧ y' ≤ p.rebate (flip r) (C.τ-c)
  plus : j=1 → twice c ≤ p.edge C.τ ∨ K.test = .plus ∧
    y ≤ p.rebate r ((twice b-p.edge C.τ)/4) ∧ y' ≤ p.rebate r ((twice c-p.edge C.τ)/4)
  lo : j=0 → C.h₀ ≤ b ∨ K.route = .low ∧ x ≤ p.Q r C.τ b ∧ x' ≤ p.Q r C.τ c
  hi : c ≤ C.h ∨ K.route = .high ∧ x ≤ p.R r C.τ b ∧ x' ≤ p.R r C.τ c
  left : j=0 → C.u ≤ b+C.l₁ ∨ if C.shared then K.test = .leg ∧ y ≤ C.M₀ b ∧ y' ≤ C.M₀ c
    else K.route = .low ∧ x ≤ C.M₀ b ∧ x' ≤ C.M₀ c
  right : j=1 → C.u ≤ b+C.l₀ ∨ if C.shared then K.test = .leg ∧ y ≤ C.M₁ b ∧ y' ≤ C.M₁ c
    else K.route = .low ∧ x ≤ C.M₁ b ∧ x' ≤ C.M₁ c
  mid : twice c ≤ C.l₀+C.l₁ ∨ if C.shared then
      K.test = .plus ∧ K.twin = false ∧ y ≤ C.M b ∧ y' ≤ C.M c
    else K.route = .high ∧ x ≤ C.M b ∧ x' ≤ C.M c

variable {K C p r l j b c x x' y y'}

lemma twice_increasing : StrictMono twice := by intro x y h; unfold twice; linarith

local macro "ticket_line " hv:ident h:ident : tactic =>
  `(tactic| (
            refine ⟨($h).1,(blend_le $hv ($h).2.1 ($h).2.2).trans_eq ?_⟩;
            simp only [blend,Law.Q,Law.R,Law.rebate,Board.M₀,Board.M₁,Board.M,twice];
            ring))

set_option maxHeartbeats 750000 in
lemma Span.at_read (d : K.Span C p r l j b c x x' y y')
    {u} (hu : u ∈ Ioo (0:ℝ) 1) (hl : b < c) :
    C.Takes p l j (blend u b c) ∧
    K.Clear C p r j (blend u b c) (blend u x x') (blend u y y') := by
  have hh := blend_open hu hl
  have hv := Ioo_subset_Icc_self hu
  have hs := twice_increasing hh.2
  refine ⟨⟨d.index,⟨d.range.1.trans_lt hh.1,hh.2.trans_le d.range.2⟩,
    fun e => hs.trans_le (d.cap e),hs.trans_le d.last,d.start.trans_lt hh.1,hs.trans_le d.stop⟩,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro hz
    have he := d.minus.resolve_left ((hh.1.trans_le hz).not_ge)
    ticket_line hv he
  · intro hj hz
    have he := (d.plus hj).resolve_left (hz.trans_lt hs).not_ge
    ticket_line hv he
  · intro hj hz
    have he := (d.lo hj).resolve_left (hh.1.trans_le hz).not_ge
    ticket_line hv he
  · intro hz
    have he := d.hi.resolve_left (hz.trans_lt hh.2).not_ge
    ticket_line hv he
  · intro hj hz
    have he := (d.left hj).resolve_left (by linarith [hh.1])
    by_cases ht : C.shared <;> simp only [ht,ite_true] at he ⊢ <;> ticket_line hv he
  · intro hj hz
    have he := (d.right hj).resolve_left (by linarith [hh.1])
    by_cases ht : C.shared <;> simp only [ht,ite_true] at he ⊢ <;> ticket_line hv he
  intro hz
  have he := d.mid.resolve_left (hz.trans_lt hs).not_ge
  by_cases ht : C.shared <;> simp only [ht,ite_true] at he ⊢
  · refine ⟨he.1,he.2.1,(blend_le hv he.2.2.1 he.2.2.2).trans_eq ?_⟩
    unfold Board.M twice blend; ring
  ticket_line hv he

variable [regime : Policy] {V : Prices} {H F : Family} {R : Rates}
  {a s v w : ℝ} {paired : Bool}

def expected (K : Ticket) (R : Rates) (x x' y y') :=
  mean (fun t => K.price R (blend t x x') (blend t y y'))

theorem integrate (h : Funds V H F R a s) (hk : 2*p.k+p.Δ = 0)
    (f : C.Fits p v w) (hx : -0.5 < x) (hx' : -0.5 < x') (hy : -0.5 < y) (hy' : -0.5 < y')
    (mt : K.twin → paired) (hj : j=0 ∨ j=1) (hl : b ≤ c)
    (tk : ∀ i, (if K.twin then i=0 ∨ i=1 else i=j) → K.Span C p r l i b c x x' y y') :
    a*(s*((c-b)*K.expected R x x' y y') - (s-1)*((c-b)*K.forgone)) ≤
      (C.lane p r V H F v w l paired j).pay b c := by
  let g (t) := K.price R (blend t x x') (blend t y y')
  have hg : Continuous g := by unfold g; fun_prop
  refine le_trans (le_of_eq ?_) (Stream.segment _ (f := fun t => a*(s*g t-(s-1)*K.forgone))
    (by fun_prop) hl ?_)
  · rw [mean.mul,mean.sub (by fun_prop) continuous_const,mean.constant,mean.mul]
    change a*(s*((c-b)*mean g) - (s-1)*((c-b)*K.forgone)) = _
    ring
  intro u hu hbc
  have above {x y} (h : -0.5 < x) (k : -0.5 < y) : -0.5 < blend u x y := by
    have hh := blend_le (Ioo_subset_Icc_self hu) (min_le_left x y) (min_le_right x y)
    rw [blend_same] at hh
    exact (lt_min h k).trans_le hh
  exact collect h hk f (above hx hx') (above hy hy') mt hj (fun i hi => (tk i hi).at_read hu hbc)

end Row.Ticket
end
end Shannon
