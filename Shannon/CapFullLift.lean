module

public import Shannon.CapFullTerm

@[expose] public section

/-!
# The projected point and signed input formulas

A tape stores binary frequencies and the first shares in sums. For
three or four summands, the remaining shares are normalized exactly
after every split. Each estimate compares one explicit signed input
against the logarithm of its actual value.
-/
namespace Shannon.CapFull.Lift
open Ledger Term
abbrev Tape := ℕ → ℕ

def scaled (r : ℚ) (a : Term) := prod (lit r) a
def plus (w : ℕ) (a b : Term) := sum (frac w) a b
def half (w : ℕ) (z : Term) := scaled (1/2) (ordered w (lit 1) z)
def square (w : ℕ) (a b : Term) := scaled (1/8) (root (ordered w a b))

def zero (r : Tape) :=
  square (r 2) (ordered (r 1) (lit 16) (lit 12))
    (plus (r 0) (lit 8) (scaled (2*1.011999078) (slot 0)))

def point (r : Tape) (j : ℕ) (z : Term) :=
  let w := ordered (r j) (lit 1) z
  let second := plus (r (j+1)) (lit 8) (scaled 4 w)
  let third := plus (r (j+2)) (lit 8) (scaled 1.005999539 (prod (slot 0) w))
  square (r (j+4)) (ordered (r (j+3)) (lit 16) second) third

def first (r : Tape) (j : ℕ) (z : Term) :=
  half (r (j+7)) (half (r (j+6)) (half (r (j+5)) (point r j z)))

def height (r : Tape) :=
  let z := half (r 6) (half (r 5) (half (r 4) (half (r 3) (zero r))))
  plus (r 7) (lit (24/(1-1/128))) (scaled (12/(1-1/128)) z)

def select (r : Tape) :=
  let z := half (r 4) (half (r 3) (zero r))
  let q := frac (r 5)
  let u := frac (r 6)
  let v := frac (r 7)
  sum q (lit (24/(1-1/8))) (sum (u/(1-q)) (scaled (3/8*1.000705828/(1-1/8)) (slot 0))
    (sum (v/(1-q-u)) (scaled (12/(1-1/8)) (zero r)) (scaled (12/8/(1-1/8)) z)))

def p1 : ℚ := 3/4 + 3/8/8 - (1/8)^2/8
def p2 : ℚ := 1 - (1/4)/2 + 3*(1/4)^2/4 - (1/4)^3/4
def p3 : ℚ := 1 - (1/8)/2 + 3*(1/8)^2/4 - (1/8)^3/4

def armT (r : Tape) :=
  let z := first r 0 (scaled (1/96) (slot 1))
  let v := plus (r 8) (scaled ((1-1/8)/96) (slot 2)) (scaled (1/8/8) z)
  let q := frac (r 17)
  let u := frac (r 18)
  sum q (scaled (3/p1) (slot 1))
    (sum (u/(1-q)) (scaled (3*(1-1/8)/(8*p1)) (slot 2))
      (scaled (9/8/(2*p1)) (first r 9 v)))

def second (r : Tape) :=
  plus (r 0) (scaled (p1/384) (slot 1)) (lit ((1-p1)/32))

def third (r : Tape) :=
  plus (r 0) (scaled (p2/1536) (slot 1)) (lit ((1-p2)/128))

def repeatPoint (r : Tape) (j : ℕ) (a b : ℚ) (z : Term) :=
  plus (r (j+5)) (scaled a (slot 2)) (scaled b (point r j z))

def armW (r : Tape) :=
  let v := repeatPoint r 1 (1/512) (1/64) (second r)
  let w := repeatPoint r 7 (1/512) (1/64) v
  plus (r 13) (scaled (1344/p2) (second r)) (scaled (84/p2) w)

def armB (r : Tape) := scaled 1632 (second r)

def armC (r : Tape) :=
  let v := repeatPoint r 1 (7/12288) (1/512) (third r)
  let w := repeatPoint r 7 (7/12288) (1/512) v
  plus (r 13) (scaled (5760/p3) (third r)) (scaled (180/p3) w)

def armD (r : Tape) :=
  plus (r 0) (scaled (24960*p3/6144) (slot 1)) (lit (24960*(1-p3)/512))

def higher (r : Tape) (j : ℕ) :=
  let x : ℚ := 1/2^j
  plus (r 0) (scaled (4*(1+x/2)*(1-2*x)) (slot 1)) (lit (96*x*(1+x/2)))

end Shannon.CapFull.Lift
