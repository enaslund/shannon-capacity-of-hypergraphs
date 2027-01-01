module

public import F11.Masks
public import F11.Templates

/-! Finite checks of the templates, including the smaller orders used in one step. -/

@[expose] public section
namespace Shannon.F11.Sites

def Inside (l : List Entry) (s : Box) : Prop := ∀ e ∈ l, Fits (box (view e)) s

instance (l : List Entry) (s : Box) : Decidable (Inside l s) := by unfold Inside; infer_instance

private theorem test {l extra : List Entry} (n : ℕ)
    (h : ∀ a ∈ l ++ extra, (view a).length = n)
    (c : check l extra = true) : Test l extra :=
  checked (fun a ha b hb => (h a ha).trans (h b hb).symm) c

theorem zero_test : Test level0 (level1 ++ level4) :=
  test 2 (by decide +kernel) (by decide +kernel)
theorem one_test : Test level1 [] :=
  test 2 (by decide +kernel) (by decide +kernel)
theorem four_test : Test level4 [] :=
  test 2 (by decide +kernel) (by decide +kernel)

theorem zero_in : Inside level0 [(front .v0).toFinset, B] := by decide +kernel
theorem one_in : Inside level1 [(front .v1).toFinset, B] := by decide +kernel
theorem four_in : Inside level4 [(front .v4).toFinset, B] := by decide +kernel

theorem ab_in : Inside ruleAB [A,B] := by decide +kernel
theorem abd_in : Inside ruleABD [A,B,D] := by decide +kernel
theorem aabb_in : Inside ruleAABB [A,A,B,B] := by decide +kernel

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem ab_test : Test ruleAB [] :=
  test 2 (by decide +kernel) (by decide +kernel)
theorem abd_test : Test ruleABD [] :=
  test 3 (by decide +kernel) (by decide +kernel)
theorem aabb_test : Test ruleAABB [] :=
  test 4 (by decide +kernel) (by decide +kernel)

end Shannon.F11.Sites
