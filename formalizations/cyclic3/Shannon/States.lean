module

public import Shannon.Recursion
public import Shannon.Slopes

/-!
# Closed set of attainable bounds

Both finite updates and lowering either branch price preserve the
closure of the finite states. This permits arbitrary finite combinations
of ordinary and limiting updates.
-/

@[expose] public section
noncomputable section
namespace Shannon.Parity
open Filter Topology

def State (V : Valuation) (δ y z : ℝ) :=
  (δ,y,z) ∈ closure {x : ℝ × ℝ × ℝ | FiniteState V x.1 x.2.1 x.2.2}

namespace State
variable {V : Valuation} {δ y z d e : ℝ}

lemma of_finite (h : FiniteState V δ y z) : State V δ y z := subset_closure h

lemma initial (V : Valuation) : State V 1 (2 * V.B 1 1) (V.F 1 2) :=
  of_finite (FiniteState.initial V)

lemma approx (h : State V δ y z) : ∃ a b c : ℕ → ℝ, (∀ n, FiniteState V (a n) (b n) (c n)) ∧
    Tendsto a atTop (𝓝 δ) ∧ Tendsto b atTop (𝓝 y) ∧ Tendsto c atTop (𝓝 z) := by
  obtain ⟨x, hx, e⟩ := mem_closure_iff_seq_limit.mp h
  exact ⟨fun n => (x n).1, fun n => (x n).2.1, fun n => (x n).2.2, hx, e.fst_nhds,
    e.snd_nhds.fst_nhds, e.snd_nhds.snd_nhds⟩

lemma limit {a b c : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 δ))
    (hb : Tendsto b atTop (𝓝 y)) (hc : Tendsto c atTop (𝓝 z))
    (h : ∀ᶠ n in atTop, State V (a n) (b n) (c n)) : State V δ y z :=
  isClosed_closure.mem_of_tendsto (ha.prodMk_nhds (hb.prodMk_nhds hc)) h

lemma nonneg (h : State V δ y z) : 0 ≤ δ ∧ 0 ≤ y ∧ 0 ≤ z := by
  obtain ⟨_, _, _, hs, ha, hb, hc⟩ := h.approx
  exact ⟨ge_of_tendsto' ha fun n => (hs n).nonneg.1,
    ge_of_tendsto' hb fun n => (hs n).nonneg.2.1, ge_of_tendsto' hc fun n => (hs n).nonneg.2.2⟩

lemma down (h : State V δ y z) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ey : u ≤ y) (ez : v ≤ z) : State V δ u v := by
  obtain ⟨a,b,c,f,ha,hb,hc⟩ := h.approx
  have hy := hb.min (tendsto_const_nhds (x := u))
  have hz := hc.min (tendsto_const_nhds (x := v))
  rw [min_eq_right ey] at hy
  rw [min_eq_right ez] at hz
  refine limit ha hy hz (.of_forall fun n => of_finite ?_)
  exact (f n).down (le_min (f n).nonneg.2.1 hu) (le_min (f n).nonneg.2.2 hv)
    (min_le_left _ _) (min_le_left _ _)

theorem step (h : State V δ y z) (hd : 0 ≤ d) (he : 0 ≤ e) (hw : V.B d e ≤ 1) :
    State V (d*δ) (V.B (d*y+e*δ) (e*z)) (V.B (d*z) (e*y)) := by
  obtain ⟨a,b,c,f,ha,hb,hc⟩ := h.approx
  apply limit (ha.const_mul d)
    (V.B_gauge.tendsto ((hb.const_mul d).add (ha.const_mul e)) (hc.const_mul e))
    (V.B_gauge.tendsto (hc.const_mul d) (hb.const_mul e))
  exact .of_forall fun n => of_finite ((f n).step hd he hw)

theorem bound (h : State V δ y z) : 3 * V.F δ y ≤ V.t^4 := by
  obtain ⟨a,b,c,f,ha,hb,_⟩ := h.approx
  exact le_of_tendsto' ((V.F_gauge.tendsto ha hb).const_mul 3) fun n => (f n).bound

end State
end Shannon.Parity
