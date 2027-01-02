module

public import F5Lines.Propagation

/-!
# An integer certificate for the iteration

Triples have denominator S = 10^70. The four role weights and half
the cost bound have common denominator M = 2 S² (including at the seed).
A move uses input ratio p/q and proposed output ratio r/s. Its residual
has denominator M q s E, where E is the bonus denominator.
-/

@[expose] public section
namespace Shannon.Lines.Cert

def S : ℕ := 10^70
def M : ℕ := 2*S^2
def E : ℕ := 10^12
def targetN : ℕ := 2208299673146382193638823438372424544225565078 * 10^25

structure Triple where
  h : ℕ
  l : ℕ
  e : ℕ

structure Data where
  a : ℕ
  b : ℕ
  c : ℕ
  f : ℕ
  half : ℕ
  threshold : ℕ
  bonus : ℕ

structure Move where
  d : Data
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ

namespace Move
variable (m : Move)

def growth := (m.d.a + m.d.b)*m.p + (m.d.c + m.d.f)*m.q

def res := 2*m.growth*m.r*E - (2*E + m.d.bonus)*m.d.f*m.p*m.s

def rounded (x : ℕ) := 2*(x*m.q + m.d.c*m.p)*m.s*E*S / m.res

def result : Triple := ⟨m.rounded m.d.a, m.rounded m.d.b, m.rounded 0⟩

/-- Check positivity and the upper bound needed to apply the marked-word bonus. -/
def valid := decide (0 < m.p ∧ 0 < m.q ∧ 0 < m.s ∧ 0 < m.res ∧
  (m.d.bonus = 0 ∨ 2*m.growth*m.r*100 ≤ (m.d.threshold+200)*m.d.f*m.p*m.s))

end Move

def Data.equal (d : Data) : Move :=
  let p := d.half - (d.c + d.f)
  let q := d.a + d.b
  ⟨d, p, q, p, q⟩

def initial : Data := ⟨M, M, M, 0, targetN^2, 0, 0⟩

def first := initial.equal.result

/-- Odd stages use the first triple on the right. Even stages reuse
the current triple on both sides. -/
def stage (i : ℕ) (t : Triple) : Data :=
  let u := t.h + t.l
  let x := first.h
  let y := first.e
  if i % 2 = 1 then
    ⟨2*(2*x*u), 2*(2*x*t.e+y*u), 2*(2*x*u), 2*(x*u), 4*targetN^2,
      if i = 1 then 815 else 825, if i = 1 then 938289813 else 936668068⟩
  else
    let a := t.h^2 + t.l^2 + t.e*u
    ⟨2*a, 2*a, 2*u^2, 2*(2*t.h*t.l), 4*targetN^2,
      if i = 2 then 887 else 880, if i = 2 then 930799580 else 931103971⟩

def second := (stage 1 first).equal.result
def third := (stage 2 second).equal.result
def fourth := (stage 3 third).equal.result

def z₀ : ℕ := 7275797323105333282467970084483478235640250436892032156 * 10^15
def z₁ : ℕ := 7294338081924830390169813823870826921748922235422333059 * 10^15
def z₂ : ℕ := 7298251754518018180082008403973179356793692086736454389 * 10^15

def row₀ : Move := ⟨stage 3 third, z₀, S, z₁, S⟩
def row₁ : Move := ⟨stage 3 third, z₁, S, z₂, S⟩
def row₂ : Move := ⟨stage 4 fourth, z₂, S, z₀, S⟩

/-- Check the equal-ratio tail of a branch, including its final obstruction. -/
def chain : ℕ → ℕ → Triple → Bool
  | 0, _, t => decide (2*S < t.h + t.l)
  | k+1, i, t =>
    let m := (stage i t).equal
    m.valid && chain k (i+1) m.result

def branch (m : Move) (i : ℕ) := m.valid && chain 80 (i+1) m.result

end Shannon.Lines.Cert
