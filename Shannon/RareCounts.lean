module

public import Shannon.RareLookup

@[expose] public section
set_option maxHeartbeats 4000000

/-! # Exact multiplicities in the six-bit rule -/

namespace Shannon.Layer.Active.Rare
open Flags

abbrev Test := Bit × Bit → Bool

def count (p : Test) : ℕ := ∑ t, if p t then 1 else 0

def keptUpper : Test := fun z => use z.1 z.2

def visit (p : Path) : Test :=
  fun z => (read z.1 z.2).any (fun r => decide (r.1=p))

def label {m : ℕ} (p : Path) (f : Bit → Vector m) (x : Vector m) : Test :=
  fun z => (read z.1 z.2).any (fun r => decide (r.1=p ∧ f r.2 = x))

theorem upper_count : count keptUpper = 3256 := by decide +kernel
theorem center_count : count (visit C) = 448 := by decide +kernel
theorem arm_counts : ∀ s, count (visit (B₀ s)) = 384 ∧ count (visit (B₁ s)) = 128 ∧
    count (visit (R s)) = 512 ∧ count (visit (T s)) = 16 := by decide +kernel

theorem d_counts : ∀ s, ∀ x : Vector 3, x ≠ 0 → count (label (D s) psi x) = 64 := by
  decide +kernel

theorem q_counts : ∀ s, ∀ x : Vector 5, x ≠ 0 → count (label (Q s) five x) = 2 := by
  decide +kernel

theorem i_counts : ∀ x : Bit, count (label I id x) = 1 := by decide +kernel

end Shannon.Layer.Active.Rare

