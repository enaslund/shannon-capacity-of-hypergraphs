module

public import Shannon.RareLookup

@[expose] public section

namespace Shannon.Layer.Active.Rare

/-- Divide the 64 first words into four groups for independent kernel checks. -/
def bits (a : Fin 4) (b : Fin 16) : Bit :=
  fun i => if (16*a.val + b.val).testBit i.val then 1 else 0

theorem covers : ∀ i : Bit, ∃ a b, bits a b = i := by decide +kernel

def validGroup (a : Fin 4) : Prop :=
  ∀ (b : Fin 16) (j k : Bit),
    let i := bits a b
    accepted (read i j) (read i k) (read i (j+k)) = true ∧
    accepted (read i j) (read j k) (read k i) = true

end Shannon.Layer.Active.Rare
