module

public import CompleteGraph.Explicit.Affine
public import CompleteGraph.Explicit.At150
public import CompleteGraph.Explicit.At450
public import CompleteGraph.Explicit.At2400

@[expose] public section

/-!
# Affine cube bounds for all n ≥ 4

Each comparison uses a single tangent to the appropriate logarithmic
estimate. Slopes nearer the limiting coefficient have smaller savings
in the constant term.
-/

namespace Shannon.Complete
open Trial.Table.Explicit

variable {n : ℕ}

theorem cube_transition (hn : 4 ≤ n) : k n ^ 3 < 42.05*(n:ℝ)-100.8 := by
  have e := LogBounds.lower 125 1 4827292000000000 (by decide +kernel)
  norm_num at e
  apply line hn (At150.bound hn (log_lower hn (by norm_num))) 4.5709 125 <;>
    norm_num
  linarith only [e]

theorem cube_intermediate (hn : 4 ≤ n) : k n ^ 3 < 42.025*(n:ℝ)-94.4 := by
  have e := LogBounds.lower 455 1 6118618000000000 (by decide +kernel)
  norm_num at e
  apply line hn (At450.bound hn (log_lower hn (by norm_num))) 5.8494 455 <;>
    norm_num
  linarith only [e]

theorem cube_42 (hn : 4 ≤ n) : k n ^ 3 < 42*(n:ℝ)-67.3 := by
  have e := LogBounds.lower 2229 1 7709002000000000 (by decide +kernel)
  norm_num at e
  apply line hn (At2400.bound hn (log_lower hn (by norm_num))) 7.4269 2229 <;>
    norm_num
  linarith only [e]

theorem cube_4199 (hn : 4 ≤ n) : k n ^ 3 < 41.99*(n:ℝ)-33.1 := by
  have e := LogBounds.lower 4828 1 8482171000000000 (by decide +kernel)
  norm_num at e
  apply line hn (cube_middle hn) 8.1944 4828 <;>
    norm_num
  linarith only [e]

theorem cube_41985 (hn : 4 ≤ n) : k n ^ 3 < 41.985*(n:ℝ)-2.4 := by
  have e := LogBounds.lower 7719 1 8951371000000000 (by decide +kernel)
  norm_num at e
  apply line hn (cube_middle hn) 8.6636 7719 <;>
    norm_num
  linarith only [e]

theorem cube_uniform (hn : 4 ≤ n) : k n ^ 3 < 41.9847*(n:ℝ)-0.1 := by
  have e := LogBounds.lower 7951 1 8980971000000000 (by decide +kernel)
  norm_num at e
  apply line hn (cube_middle hn) 8.6932 7951 <;>
    norm_num
  linarith only [e]

end Shannon.Complete
