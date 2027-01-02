module

public import Shannon.Bands

@[expose] public section

/-! # Exact prices for the two undivided intervals -/

namespace Shannon
open Set Alphabet

noncomputable def Stream.mirror (G : Stream) : Stream where
  cost q := G (1-q/2)
  pos _ := G.pos _
  int l r := by
    have h := G.affine_int (-1/2) 1 l r (by norm_num)
    simp_rw [show ∀ q : ℝ, 1-q/2 = -1/2*q+1 by intro q; ring]
    exact h

lemma Stream.mirror_pay (G : Stream) (l r) :
    G.mirror.pay (Row.flip r) (Row.flip l) = 2*G.pay l r := by
  simp only [Stream.pay,Stream.mirror,Row.flip]
  simp_rw [show ∀ q : ℝ, 1-q/2 = -1/2*q+1 by intro q; ring]
  rw [intervalIntegral.integral_comp_mul_add G.cost (by norm_num : (-1:ℝ)/2 ≠ 0),
    smul_eq_mul,show -1/2*(2-2*r)+1 = r by ring,show -1/2*(2-2*l)+1 = l by ring,
    intervalIntegral.integral_symm]
  ring

namespace Row

structure Part where
  P : Portion
  n : ℕ

namespace Part
variable (K : Part) (A : Register) (R : Ramp) (up : Bool)

def beginAt := if up then K.P.right else K.P.l
def endAt := if up then K.P.left else K.P.r
def top := if up then K.P.right else K.P.r
def fee := A.p.feeFace R.x (K.beginAt up) (K.endAt up)
def exempt := (K.top up).le (R.border A.p)

def check :=
  K.P.check && K.P.valid A.p && (if up then K.P.high R A.p else K.P.low R A.p) &&
  (K.exempt A R up || K.P.check_fee A.toBook (K.fee A R up) K.n)

def revenue :=
  if K.exempt A R up then K.P.plain A.toBook
  else K.P.charged A.toBook (K.fee A R up) K.n

noncomputable section
variable [regime : Policy] {K A R up} {v u : ℝ}

def whereAt (up : Bool) (q : ℝ) := if up then 1-q/2 else q

omit regime in
lemma tile (K : Part) (v u) (up : Bool) :
    ((K.beginAt up).tile (K.endAt up)).eval v u = whereAt up (K.P.x.eval v u) := by
  cases up <;> simp [beginAt,endAt,Portion.left,Portion.right,whereAt,Portion.x,blend]
  ring

omit regime in
lemma below (hv : v ∈ Icc (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (hr : K.P.l.eval v < K.P.r.eval v) (hp : A.p.Proper) (h : K.exempt A R up) :
    whereAt up (K.P.x.eval v u) < hp.law.b (R.atRow v).x-3*hp.law.D := by
  have he : (K.top up).eval v ≤ hp.law.b (R.atRow v).x-3*hp.law.D := by
    simpa [Ramp.border,Params.eval_upper _ hp,Ramp.atRow] using! Edge.mono hv h
  refine lt_of_lt_of_le ?_ he
  cases up <;> simp [whereAt,top,Portion.right,Portion.x]
  · exact (blend_open hu hr).2
  exact div_lt_div_of_pos_right (blend_open hu hr).1 (by norm_num)

def onSide (G : Stream) (up : Bool) := if up then G.mirror else G

lemma bound (D : Stage A) (hv : v ∈ Icc (0:ℝ) 1) (d : (R.atRow v).Fits D.law)
    (h : K.check A R up) :
    D.a*(K.revenue A R up).eval v D.s ≤
      (onSide (D.stream d R.m.real) up).pay (K.P.l.eval v) (K.P.r.eval v) := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,h⟩ := h
  have he (u) (hu : u ∈ Ioo (0:ℝ) 1) (hr : K.P.l.eval v < K.P.r.eval v) :
      D.Payable d R.m.real (whereAt up (K.P.x.eval v u))
        (D.a*(D.s*A.p.t.real*K.P.value D.ok.toSound v u+(D.s-1)*bonus.fn (K.P.x.eval v u))) := by
    rw [← D.amount_eq]
    cases up
    · exact Portion.bottom hv hu hr D d b c
    exact Portion.upper hv hu hr D d a b c
  have ht (q) : onSide (D.stream d R.m.real) up q =
      D.stream d R.m.real (whereAt up q) := by cases up <;> rfl
  unfold revenue
  split
  · rename_i hg
    apply Portion.plain_bound D a hv
    intro u hu hr
    rw [ht]
    exact (he u hu hr).free (below hv hu hr D.ok.params hg)
  rename_i hn
  have hc := h.resolve_left hn
  apply Portion.charged_bound D a hc hv
  intro u hu hr
  simp only [Portion.check_fee,Bool.and_eq_true] at hc
  have hz := Face.strict hv (Ioo_subset_Icc_self hu) hc.1
  rw [fee,Params.fee_face D.ok.params,tile] at hz ⊢
  rw [ht]
  have hx := (he u hu hr).lower (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr D.hs.1) (bonus.small _).1)) D.ha.1.le)
  apply hx.charged
  rw [Face.eval_const] at hz
  norm_num [Stage.law,Ramp.atRow] at hz ⊢
  exact hz

end
end Part
end Row
end Shannon
