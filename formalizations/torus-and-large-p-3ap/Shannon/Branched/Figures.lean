module

public import Shannon.Branched.Accounts

@[expose] public section

/-! # Twelve reads on four bins -/

namespace Shannon.Probe.Bin

def steps : List Row :=
[
 ⟨5,5824200,7639800,7658100,513,1625630,1930000,10323780⟩,
 ⟨3,3094600,16400000,11094100,371,1179680,1470730,10206070⟩,
 ⟨2,2646600,18325600,12114400,356,936820,1179680,10150050⟩,
 ⟨4,3357800,12550200,8071200,438,1470730,1625630,10256020⟩,
 ⟨2,3035800,18010600,12506600,358,936820,1179680,10150050⟩,
 ⟨3,2793100,14226100,8405900,409,1179680,1470730,10206070⟩,
 ⟨4,2965300,12348800,6771300,445,1470730,1625630,10256020⟩,
 ⟨4,2341700,12394400,5774200,449,1470730,1625630,10256020⟩,
 ⟨5,3081800,9147400,4191300,513,1625630,1930000,10323780⟩,
 ⟨4,2543300,12339000,5864900,451,1470730,1625630,10256020⟩,
 ⟨5,2452900,9649000,4332900,513,1625630,1930000,10323780⟩,
 ⟨5,298400,11275800,1,443,1625630,1930000,10323780⟩
]

def amount (mid : Bool) (j : ℕ) :=
 let A := eval mid steps
 acc (A.value j) (size mid) * 1000000000 / (2 * N * A.den * D)


set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem f0 : amount false 0 = 1537599590 := by decide +kernel
theorem f1 : amount false 1 = 1223714808 := by decide +kernel
theorem f2 : amount false 2 = 1333273516 := by decide +kernel
theorem f3 : amount false 3 = 1581668490 := by decide +kernel
theorem f4 : amount false 4 = 852127791 := by decide +kernel
theorem f5 : amount false 5 = 1574779834 := by decide +kernel

theorem g0 : amount true 0 = 586792701 := by decide +kernel
theorem g1 : amount true 1 = 586792701 := by decide +kernel
theorem g2 : amount true 2 = 372164323 := by decide +kernel
theorem g3 : amount true 3 = 473529957 := by decide +kernel
theorem g4 : amount true 4 = 246872028 := by decide +kernel
theorem g5 : amount true 5 = 599427577 := by decide +kernel

end Shannon.Probe.Bin
