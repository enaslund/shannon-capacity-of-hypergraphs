module

public import Shannon.AdmSupport

@[expose] public section

/-!
# The rational discounted evolution

The right action on a supporting row is evaluated through degree 44.
Times are given in units of 10⁻²². A dyadic lower bound on the
exponential discount is obtained by 94 squarings.
-/
namespace Shannon.AdmEvolution
open Adm AdmCircuit

def grid : ℕ := 10^22
def depth : ℕ := 94
def steps : ℕ := 2^depth

def squarings (p : Term) : ℕ → Term
  | 0 => p
  | n+1 => let q := squarings p n; prod q q

def discount (tick : ℕ) :=
  squarings (frac (grid * steps - tick) (grid * steps)) depth

def act (l U W B C : Term) (p : Tr Term) : Tr Term :=
  ⟨add (prod p.b W) (prod p.c U),
    add (prod (prod p.b B) U) (prod (prod p.c l) W),
    prod (prod p.b C) W⟩

def byTerm (z : Term) (p : Tr Term) : Tr Term :=
  ⟨prod z p.a,prod z p.b,prod z p.c⟩

def addRow (p q : Tr Term) : Tr Term := ⟨add p.a q.a,add p.b q.b,add p.c q.c⟩

def partialSum (tick : ℕ) (l U W B C : Term) (p : Tr Term) :
    ℕ → Tr Term × Tr Term
  | 0 => (p,p)
  | j+1 =>
    let (r,q) := partialSum tick l U W B C p j
    let r' := act l U W B C r
    let t := frac (tick^(j+1)) (grid^(j+1) * (j+1).factorial)
    (r',addRow q (byTerm t r'))

def evolve (tick : ℕ) (l U W B C : Term) (p : Tr Term) : Tr Term :=
  byTerm (discount tick) (partialSum tick l U W B C p 44).2

end Shannon.AdmEvolution
