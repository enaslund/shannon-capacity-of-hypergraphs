module

public import Shannon.Physical

@[expose] public section

/-! # Five explicit counts of blocks modulo 101 -/

namespace Shannon.Example
open Rule

def clipped : Rule :=
  ⟨0,3,200,1,0,fun x => ↑(x-76 : ℕ),fun x => ↑(x-76 : ℕ)⟩

def linear (d p L : ℤ) (c : ℕ) (r : ℤ) : Rule :=
  ⟨d,p,L,c,r,fun x => 2*x,fun x => 50*x⟩

set_option maxHeartbeats 8000000

lemma pooled : clipped.Counts 8 8 35 101 39697 := by
  simp only [Counts,c₂,c₁,c₀,count,eval_sum]
  decide +kernel

lemma row44 : (linear 180 10 68 124 655).Counts 4 4 43 298 6082 := by
  simp only [Counts,c₂,c₁,c₀,count,eval_sum]
  decide +kernel

lemma row48 : (linear 168 21 178 50 400).Counts 4 8 43 134 15283 := by
  simp only [Counts,c₂,c₁,c₀,count,eval_sum]
  decide +kernel

lemma row84 : (linear 156 8 66 125 520).Counts 8 4 35 648 9788 := by
  simp only [Counts,c₂,c₁,c₀,count,eval_sum]
  decide +kernel

lemma row88 : (linear 168 17 309 30 222).Counts 8 8 35 122 38812 := by
  simp only [Counts,c₂,c₁,c₀,count,eval_sum]
  decide +kernel

end Shannon.Example
