module

public import F5Lines.Certificate

/-!
# Soundness of a rational move

A checked move with a failed return bounds the price of its rounded
triple. For the equal-ratio choice the failure inequality is automatic.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines.Cert
open Table

theorem Spos : (0:ℝ) < S := Nat.cast_pos.mpr (by decide +kernel)
theorem Mpos : (0:ℝ) < M := Nat.cast_pos.mpr (by decide +kernel)
theorem Epos : (0:ℝ) < E := Nat.cast_pos.mpr (by decide +kernel)

def target : ℝ := targetN / (S : ℝ)

def Triple.Good (t : Triple) (V : Price) :=
  V.v (H (t.h/S) (t.l/S) (t.e/S)) ≤ 2

def Data.cost (d : Data) : ℝ := 2*(d.half:ℝ)/M

structure Data.Sound (d : Data) (V : Price) : Prop where
  budget : Budget V d.cost (d.a/M) (d.b/M) (d.c/M) (d.f/M)
  gain : d.bonus = 0 ∨ Gain V (d.threshold/100) (d.bonus/E)

namespace Move
variable {V : Price} (m : Move)

def input : ℝ := (m.p:ℝ)/m.q
def output : ℝ := (m.r:ℝ)/m.s

def factor : ℝ := 2*(m.growth:ℝ)/(M*m.q)
def residual : ℝ := (m.res:ℝ)/(M*m.q*m.s*E)

def Fails (V : Price) :=
  Y V (m.d.a/M) (m.d.b/M) (m.d.c/M) (m.d.f/M) m.input ≤ m.factor * m.output

theorem factor_eq (hq : 0 < m.q) :
    U (m.d.a/M) (m.d.b/M) (m.d.c/M) (m.d.f/M) m.input = m.factor := by
  unfold U input factor growth
  push_cast
  have := Mpos
  field_simp
  ring

theorem residual_eq (hq : 0 < m.q) (hs : 0 < m.s) (hr : 0 < m.res) :
    m.residual = m.factor*m.output - (2 + m.d.bonus/(E:ℝ))*(m.d.f/M*m.input) := by
  unfold residual factor output input
  rw [res, Nat.cast_sub (Nat.lt_of_sub_pos hr).le]
  push_cast
  have hm := Mpos
  have he := Epos
  field_simp

theorem threshold (hq : 0 < m.q) (hs : 0 < m.s)
    (h : 2*m.growth*m.r*100 ≤ (m.d.threshold+200)*m.d.f*m.p*m.s) :
    m.factor*m.output ≤ (m.d.threshold/(100:ℝ)+2)*(m.d.f/M*m.input) := by
  have hn : 2*(m.growth:ℝ)*m.r*100 ≤ ((m.d.threshold:ℝ)+200)*m.d.f*m.p*m.s := by
    exact_mod_cast h
  unfold factor output input
  have := Mpos
  field_simp
  linarith only [hn]

theorem rounding (hq : 0 < m.q) (hs : 0 < m.s) (x : ℕ) :
    m.residual * (m.rounded x / S) ≤ 2*(x/M + m.d.c/M*m.input) := by
  have hh : (m.rounded x:ℝ) * m.res ≤ 2*((x:ℝ)*m.q + m.d.c*m.p)*m.s*E*S := by
    exact_mod_cast Nat.div_mul_le_self (2*(x*m.q + m.d.c*m.p)*m.s*E*S) m.res
  unfold residual input
  have hm := Mpos
  have he := Epos
  have hS := Spos
  field_simp
  linarith only [hh]

theorem good (hd : m.d.Sound V) (hv : m.valid = true) (hy : m.Fails V) :
    m.result.Good V := by
  simp only [valid, decide_eq_true_eq] at hv
  obtain ⟨hp, hq, hs, hr, ht⟩ := hv
  have hm := Mpos
  have he := Epos
  have hres : 0 < m.residual := by unfold residual; positivity
  have hin : 0 < m.input := by unfold input; positivity
  have eq := m.factor_eq hq
  have hl : L V (m.d.a/M) (m.d.b/M) (m.d.c/M) m.input ≤ m.residual := by
    rw [m.residual_eq hq hs hr, ← eq]
    apply Table.residual (θ := m.d.threshold/100) (by positivity)
    · rw [eq]; exact hy
    rcases hd.gain with hb|hb
    · left; simp [hb]
    rcases ht with h|h
    · left; simp [h]
    exact .inr ⟨hb, by rw [eq]; exact m.threshold hq hs h⟩
  exact normalize hres hl (m.rounding hq hs m.d.a) (m.rounding hq hs m.d.b)
    (by simpa [result] using m.rounding hq hs 0)

end Move

theorem Data.Sound.advance {V : Price} {d : Data} (hd : d.Sound V) (hv : d.equal.valid = true) :
    d.equal.result.Good V := by
  apply d.equal.good hd hv
  simp only [Move.valid, decide_eq_true_eq] at hv
  have hp : 0 < d.half - (d.c+d.f) := hv.1
  have hq : 0 < d.a+d.b := hv.2.1
  have he : d.equal.factor = d.cost := by
    have e : d.equal.growth = d.half*(d.a+d.b) := by
      simp only [equal, Move.growth]
      rw [mul_comm (d.a+d.b), ← add_mul, Nat.sub_add_cancel (Nat.lt_of_sub_pos hp).le]
    rw [Move.factor, e]
    simp only [Data.cost, equal, Nat.cast_mul, Nat.cast_add]
    have := Mpos
    have hn : 0 < (d.a:ℝ)+d.b := by exact_mod_cast hq
    field_simp
  have hi : 0 < d.equal.input := by
    simp only [Move.input, equal]
    exact div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)
  have ha : 0 < d.a/(M:ℝ) + d.b/M := by
    rw [← add_div, ← Nat.cast_add]
    exact div_pos (Nat.cast_pos.mpr hq) Mpos
  have hu := d.equal.factor_eq hq
  have hh := hd.budget.equal ha hi (hu.trans he)
  rw [Move.Fails, ← hu]
  exact hh

theorem Triple.stop {V : Price} {t : Triple} (h : t.Good V) (ht : 2*S < t.h+t.l) : False := by
  have he : t.h/(S:ℝ) + t.l/S ≤ 2 := (V.H_lower _ _ _).trans h
  rw [← add_div, div_le_iff₀ Spos] at he
  exact ht.not_ge (by exact_mod_cast he)

end Shannon.Lines.Cert
