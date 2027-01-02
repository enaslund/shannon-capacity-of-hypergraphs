module

public import Shannon.MarginPlan

@[expose] public section

/-! # Reporting subtotals to the next group of columns

The four entries of a subtotal use 48 bits each in units of 10⁻¹².
They encode two endpoint prices, the negative of the quadratic error,
and the coefficient of the increase. Only the decoded values matter.
`Batch.verify` checks the direction of every rounding.
-/

namespace Shannon.Row

namespace Receipt

def pack (x : Exact) : ℕ :=
  Nat.div (Nat.mul 1000000000000 (Nat.sub (Nat.add x.p (Nat.mul 4 x.d)) x.n)) x.d

def entry (x : Revenue) :=
  pack x.base.values.l + (pack x.base.values.r <<< 48) +
    (pack (-x.base.err) <<< 96) + (pack x.extra <<< 144)

def get (x i : ℕ) : Exact :=
  ⟨Control.get x i 281474976710655,4000000000000,1000000000000,by decide⟩

def read (x : ℕ) : Totals := fun i =>
  let a := Nat.shiftRight x (Nat.mul 192 i)
  ⟨⟨⟨get a 0,get a 48⟩,-get a 96⟩,get a 144⟩

end Receipt

structure Plan where
  R : Ramp
  count : ℕ
  order : ℕ
  full : ℕ
  short : ℕ

namespace Plan
variable (P : Plan) (A : Register) (joint grow : Bool) (l r : Edge) (zs : List ℕ)

def items := Control.cells A.p P.R P.order l zs
def margins := P.R.plans A.p P.count P.full P.short

def checks (t : ℕ) :=
  Batch.verify A joint P.R P.count l r (Receipt.read t) (P.items A l zs)

def candidate : ℕ :=
  let cells := P.items A l zs
  let table := cells.map fun K => (K,K.T.run A joint)
  (List.range P.count).foldl (fun acc i =>
    let I := Edge.subinterval P.count i
    let value := table.foldl (fun total w =>
      let K := w.1
      let D := w.2.restrict I
      let income := if K.free A P.R then D.plain (K.width P.R I)
        else D.charged (K.width P.R I) A.toBook (K.fee A P.R I)
      total+income) (0:Revenue)
    acc + (Receipt.entry value <<< (192*i))) 0

variable [regime : Policy] {P A joint grow l r zs}

theorem earns {t : ℕ} (h : P.checks A joint l r zs t) :
    Batch.Earns A joint P.R P.count l r (Receipt.read t) :=
  Batch.earned (cs := P.items A l zs) h

theorem covers (P : Plan) {T : Totals} (h : Batch.Earns A joint P.R P.count 0 P.R.W T)
    (g : slab A grow P.R P.count T (P.margins A)) :
    Cover A joint grow P.R.x.l P.R.x.r :=
  Cover.part h g

end Plan
end Shannon.Row
