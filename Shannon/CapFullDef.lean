module

public import Shannon.CapShell

@[expose] public section

/-!
# Scalar prices for the twelve local signed comparisons

The first three unrestricted returns are each applied twice. A separate
signed value is kept in every dimension from five to nine. The remaining
twenty-three coordinates use an affine estimate followed by the survival
factor in dimension thirty-two.
-/
namespace Shannon.CapFull
open Tensor (Global)
open Target

def tail : ℕ → ℚ × ℚ
  | 0 =>
    let x : ℚ := 1/2^9
    ((1-x)*x^2/24, x^3/2)
  | j+1 =>
    let x : ℚ := 1/2^(j+10)
    let β := (1-x)*(1+x/2)
    let prev := tail j
    (β*prev.1, β*prev.2 + (1-x)*x^2*0.87127/2 + x^3/2)

def tailA : ℚ := (1-1/2^33)*(tail 23).1
def tailB : ℚ := (1-1/2^33)*(tail 23).2

noncomputable section
variable (V : Global cap) (k : ℝ)

def eps : ℝ := 1/8
def P1 : ℝ := 3/4 + 3*eps/8 - eps^2/8
def P2 : ℝ := 1 - (1/4)/2 + 3*(1/4)^2/4 - (1/4)^3/4
def P3 : ℝ := 1 - (1/8)/2 + 3*(1/8)^2/4 - (1/8)^3/4
def P (z : ℝ) := S V 1 z / 2
def L0 := Real.sqrt (S V (S V 16 12) (8 + 2*1.011999078*k)) / 8
def L (z : ℝ) :=
  let w := S V 1 z
  Real.sqrt (S V (S V 16 (8 + 4*w)) (8 + 1.005999539*k*w)) / 8

def H := (24 + 12*P V (P V (P V (P V (L0 V k))))) / (1-1/128)
def M := 12/128 + (1-1/128)*A V 12 (H V k) (H V k)
def f1 := M V k / 96
def I := (24 + 12*L0 V k + 12*eps*P V (P V (L0 V k)) + 3*eps*1.000705828*k) / (1-eps)
def i := A V 12 (I V k) (I V k)
def R1 (z : ℝ) := (1-eps)/96*i V k + eps/8*P V (P V (P V (L V k z)))
def v1 := R1 V k (R1 V k (f1 V k))
def T := 3*(M V k + 12*v1 V k) / P1
def t := A V 12 (T V k) (T V k)
def f2 := P1*t V k/384 + (1-P1)/32
def a := A V 12 (9*M V k/2) (9*M V k/2)
def R2 (z : ℝ) := a V k / 512 + L V k z / 64
def v2 := R2 V k (R2 V k (f2 V k))
def W := 1344*(f2 V k + v2 V k / 16) / P2
def s := A V 12 (W V k) (W V k)
def f3 := P2*s V k/1536 + (1-P2)/128
def B := 1632*f2 V k
def b := A V 12 (B V k) (B V k)
def R3 (z : ℝ) := 7*b V k / 12288 + L V k z / 512
def v3 := R3 V k (R3 V k (f3 V k))
def C := 5760*(f3 V k + v3 V k / 32) / P3
def c := A V 12 (C V k) (C V k)
def f4 := P3*c V k/6144 + (1-P3)/512
def D := 24960*f4 V k
def d := A V 12 (D V k) (D V k)

def extend (j : ℕ) (v : ℝ) :=
  let x : ℝ := 1/2^j
  4*(1+x/2)*(1-2*x)*v + 96*x*(1+x/2)
def active (j : ℕ) (v : ℝ) :=
  let x : ℝ := 1/2^j
  (1-x)*x^2*v/24 + x^3/2

def f5 := active 5 (d V k)
def U6 := extend 6 (d V k)
def v6 := A V 12 (U6 V k) (U6 V k)
def f6 := active 6 (v6 V k)
def U7 := extend 7 (v6 V k)
def v7 := A V 12 (U7 V k) (U7 V k)
def f7 := active 7 (v7 V k)
def U8 := extend 8 (v7 V k)
def v8 := A V 12 (U8 V k) (U8 V k)
def f8 := active 8 (v8 V k)
def U9 := extend 9 (v8 V k)
def v9 := A V 12 (U9 V k) (U9 V k)
def f9 := active 9 (v9 V k)

def Rare (η : ℝ) (h : ℝ → ℝ) :=
  let p := Ledger.freq 926293859649
  rightBound η + rightBound (p/2.7182818286) +
    (rightBound (capacity C3) + h p - rightBound 3)/p ≤ rightBound k

end
end Shannon.CapFull
