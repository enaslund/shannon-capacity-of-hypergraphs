module

public import Shannon.Reinvest
import Mathlib.Tactic.Eval
meta import Shannon.Reinvest

@[expose] public section

namespace Shannon.Row.Plane.Ledger

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def s₁ : Ledger := ⟨1000, eval% bare.bank true false⟩
def s₂ : Ledger := ⟨1000, eval% s₁.bank true false⟩
def j₁ : Ledger := ⟨1000, eval% bare.bank false false⟩
def j₂ : Ledger := ⟨1000, eval% j₁.bank false false⟩
def t₁ : Ledger := ⟨1000, eval% bare.bank false true⟩
def t₂ : Ledger := ⟨1000, eval% t₁.bank false true⟩

lemma s_first : bare.linked s₁ true false = true := by decide +kernel
lemma s_second : s₁.linked s₂ true false = true := by decide +kernel
lemma j_first : bare.linked j₁ false false = true := by decide +kernel
lemma j_second : j₁.linked j₂ false false = true := by decide +kernel
lemma t_first : bare.linked t₁ false true = true := by decide +kernel
lemma t_second : t₁.linked t₂ false true = true := by decide +kernel

end Shannon.Row.Plane.Ledger
