module

public import Shannon.Bernstein

@[expose] public section

/-!
# Exact data for a row comparison

The same parameters are used for the short and long rows. The
coefficient k of the shear is fixed to agree on the two lifts.
-/

namespace Shannon
open Set

namespace Exact
def mix (u a b : Exact) := (1-u)*a+u*b
@[simp] lemma real_mix (u a b) : (mix u a b).real = blend u.real a.real b.real := by
  simp [mix,blend]

def lt (a b : Exact) := !le b a
@[simp] lemma lt_iff (a b) : lt a b = true ↔ a.real < b.real := by
  rw [lt,Bool.not_eq_true',Bool.eq_false_iff,Ne,le_iff,not_le]

def billionths (x : ℕ) := rat x 1000000000
@[simp] theorem real_billionths (x) : (billionths x).real = Table.num x := by
  simp [billionths,Table.num]
end Exact

namespace Row

structure Params where
  B : Exact
  g : Exact
  d : Exact
  D : Exact
  E : Exact
  K : Exact
  η : Exact
  α : Exact
  κ : Exact
  c : Exact
  t : Exact

namespace Params
variable (p : Params) (x u : Exact)

def β := 2/3+p.D
def b := p.β+p.B*x
def A := -1/3-p.d-p.g*x
def L := p.b x-p.A x
def C := 5/4+p.E
def Φ := p.C/3+p.K*(u+1/3)+p.η*x
def μ := p.α/p.D
def M := p.L (p.A x)-p.Φ x (p.A x)
def slope := p.K-(p.B+p.g)
def Δ := 2*p.B+2*p.E-5/2-6*p.D

structure Proper : Prop where
  Bpos : 0 ≤ p.B.real
  Dpos : 0 < p.D.real
  Dsmall : 3*p.D.real < 2
  apos : 0 ≤ p.α.real
  kpos : 0 ≤ p.κ.real
  gpos : 0 ≤ p.g.real
  dpos : 0 < p.d.real
  dsmall : 3*p.d.real < 1
  eta : 0 ≤ p.η.real
  cp : 0 < p.c.real
  tp : p.t.real ∈ Ioc (0:ℝ) 1
  tilt : 0 < p.slope.real

noncomputable section
variable {p} (h : p.Proper)

def Proper.law : Law :=
  ⟨p.B.real,p.D.real,p.α.real,p.κ.real,p.g.real,p.d.real,p.K.real,p.η.real,
    p.E.real,-p.Δ.real/2,h.Bpos,h.Dpos,h.Dsmall,h.apos,h.kpos,h.gpos,h.dpos,h.dsmall,h.eta⟩

@[simp] lemma real_β (p : Params) : p.β.real = 2/3+p.D.real := by simp [β]
@[simp] lemma real_b (p : Params) : (p.b x).real = p.β.real+p.B.real*x.real := by simp [b]
@[simp] lemma real_A (p : Params) : (p.A x).real = -1/3-p.d.real-p.g.real*x.real := by simp [A]
@[simp] lemma real_L (p : Params) : (p.L x).real = (p.b x).real-(p.A x).real := by simp [L]
@[simp] lemma real_C (p : Params) : p.C.real = 5/4+p.E.real := by simp [C]
@[simp] lemma real_Φ (p : Params) :
    (p.Φ x u).real = p.C.real/3+p.K.real*(u.real+1/3)+p.η.real*x.real := by simp [Φ]
@[simp] lemma real_M (p : Params) :
    (p.M x).real = (p.L (p.A x)).real-(p.Φ x (p.A x)).real := by simp [M]
@[simp] lemma real_slope (p : Params) :
    p.slope.real = p.K.real-(p.B.real+p.g.real) := by simp [slope]
@[simp] lemma real_μ (p : Params) : p.μ.real = p.α.real/p.D.real := by simp [μ]
@[simp] lemma real_Δ (p : Params) :
    p.Δ.real = 2*p.B.real+2*p.E.real-5/2-6*p.D.real := by simp [Δ]

lemma Proper.tilt' : 0 < h.law.slope := by simpa [Law.slope,law] using h.tilt
lemma Proper.k : 2*h.law.k+h.law.Δ = 0 := by simp [Law.Δ,law]; ring
end
end Params

structure Formula where
  a : Exact
  b : Exact
  c : Exact
  d : Exact
  e : Exact
  f : Exact
  g : Exact
  r : Exact
  start : Exact
  rate : Exact

namespace Formula
variable (R : Formula) (p : Params) (x z : Exact)

noncomputable def real : Rebate :=
  ⟨R.a.real,R.b.real,R.c.real,R.d.real,R.e.real,R.f.real,R.g.real,
    R.r.real,R.start.real,R.rate.real⟩

def poly :=
  let v := x+1/4
  (-R.r)+z*(R.a+R.e*v+z*(R.b+R.f*v+z*(R.c+R.g*v+z*R.d)))

def primitive :=
  let v := x+1/4
  z*(-R.r+z*((R.a+R.e*v)/2+z*((R.b+R.f*v)/3+z*((R.c+R.g*v)/4+z*(R.d/5)))))

def finish := R.start+R.rate*x
def limit := (p.M x-R.finish x)/p.slope
def credit :=
  (R.primitive x (p.M x)-R.primitive x (p.M x-p.slope*min z (max 0 (R.limit p x))))/p.slope

@[simp] lemma real_poly : (R.poly x z).real = R.real.poly x.real z.real := by
  simp [real,poly,Rebate.poly,Rebate.A,Rebate.B,Rebate.C]
@[simp] lemma real_primitive :
    (R.primitive x z).real = R.real.primitive x.real z.real := by
  simp [real,primitive,Rebate.primitive,Rebate.A,Rebate.B,Rebate.C]
@[simp] lemma real_finish : (R.finish x).real = R.real.finish x.real := by
  simp [real,finish,Rebate.finish]

variable {p} (h : p.Proper)

lemma real_limit :
    (R.limit p x).real = (h.law.M x.real-R.real.finish x.real)/h.law.slope := by
  simp [limit,Params.Proper.law,Law.M,Law.L,Law.A,Law.b,Law.β,Law.Φ,Law.C,Law.slope]

lemma real_credit :
    (R.credit p x z).real = R.real.credit h.law x.real z.real := by
  simp only [credit,Rebate.credit,Rebate.stop,Exact.real_div,Exact.real_sub,real_primitive,
    Exact.real_mul,Exact.real_min,Exact.real_max,real_limit R _ h]
  simp [Params.Proper.law,Law.M,Law.L,Law.A,Law.b,Law.β,Law.Φ,Law.C,Law.slope]

end Formula
end Row
end Shannon
