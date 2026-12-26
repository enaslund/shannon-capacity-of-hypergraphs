module

public import Shannon.EdgeCheck
public import Shannon.EdgeSound

@[expose] public section

/-!
# The signed edge at the capset valuation

Normalize the two equal positive arms to one. The adaptive trees give
the stated linear estimate simultaneously at every centre weight.
Unequal arms can be replaced by their average by convexity and symmetry.
-/

namespace Shannon.Target

open Tensor

theorem signed_edge (V : Global cap) (h : capacity C3 ≤ 2.24222)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b+0.87127*a ≤ A V a b b := by
  rcases ha.eq_or_lt with he|ha
  · rw [← he,mul_zero,add_zero]
    exact signed.lower V ![0,b,b] 1
  rcases hb.eq_or_lt with he|hb
  · rw [← he,zero_add]
    exact (show 0.87127*a ≤ a by linarith).trans ((endpointLaws V).signed_single a ha.le)
  rw [(endpointLaws V).signed_scale a b ha.le hb]
  have he := Edge.estimate V h (div_pos ha hb) _ _ Edge.blocks_ok Edge.checked
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he.le hb.le)
  rw [mul_add,mul_one,← mul_assoc,mul_comm b 0.87127,mul_assoc,mul_div_cancel₀ _ hb.ne']

theorem signed_edge_avg (V : Global cap) (h : capacity C3 ≤ 2.24222)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (b+c)/2+0.87127*a ≤ A V a b c :=
  (signed_edge V h ha (by positivity)).trans ((endpointLaws V).average a b c ha hb hc)

end Shannon.Target
