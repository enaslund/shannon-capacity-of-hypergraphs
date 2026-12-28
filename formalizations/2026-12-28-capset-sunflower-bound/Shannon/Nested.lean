module

public import Shannon.NestedPrice
public import Shannon.NestedWords
public import Shannon.FiniteTree

@[expose] public section

/-!
# The nested seven-coordinate capset quotient

On the first marked side two inner quotients each have the price E/2.
Their union and six more letters give the outer ternary quotient of price
f. The second marked side uses an independent class of size 160.
-/

noncomputable section
namespace Shannon.Target.Nested
open Tensor FiniteTree

private def frame : Frame Ternary.Word where
  host := Seven.power 7
  letter := Ternary.digit
  leaves := Words.leaves
  cost _ := 1
  weight _ _ _ _ _ := by simp [Seven.power]
  pos _ _ _ := zero_lt_one
  distinct := Words.distinct
  crossing := Words.crossing
  proper := Words.proper
  check := Words.check

variable (V : Global cap)

private theorem single (i n : ℕ) (hn : 0 < n)
    (h : (i,n) ∈ Words.leaves.map (fun l => (l.1,l.2.length))) :
    Bound V frame [i] n := by
  have t := leaf V frame i n hn h
  change Bound V frame [i] (n * (1:ℝ)) at t
  rwa [mul_one] at t

private def branch (i j d : ℕ) := [i,j,j+d,j+2*d]

private theorem piece (i j d a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : ∀ t ∈ [(i,a),(j,b),(j+d,b),(j+2*d,c)],
      t ∈ Words.leaves.map (fun r => (r.1,r.2.length)))
    (hf : Fits Words.crossing ternary ![[j],[j+d],[j+2*d]])
    (hg : Fits Words.crossing Seven.sumModel ![[i],[j,j+d,j+2*d]]) :
    Bound V frame (branch i j d) (a + K V b b c) := by
  have hl := single V i a ha (h _ (by simp))
  have h₀ := single V j b hb (h _ (by simp))
  have h₁ := single V (j+d) b hb (h _ (by simp))
  have h₂ := single V (j+2*d) c hc (h _ (by simp))
  have hk := three_node ternary (by positivity : 0 < (b:ℝ)) hf h₀ h₁ h₂
  exact sum_node (by positivity : 0 < (a:ℝ)) (ternary.nonneg V ![b,b,c]) hg hl hk

set_option maxHeartbeats 6000000

private theorem left_ordinary :
    Bound V frame (branch 100000 101000 100) (u V) := by
  have h := piece V 100000 101000 100 64 64 8 (by decide) (by decide) (by decide)
    (by rw [Words.sizes]; decide +kernel)
    (by unfold Fits ternary C3; decide +kernel)
    (by unfold Fits Seven.sumModel; decide +kernel)
  norm_num at h
  exact h

private theorem right_ordinary :
    Bound V frame (branch 200000 201000 100) (u V) := by
  have h := piece V 200000 201000 100 64 64 8 (by decide) (by decide) (by decide)
    (by rw [Words.sizes]; decide +kernel)
    (by unfold Fits ternary C3; decide +kernel)
    (by unfold Fits Seven.sumModel; decide +kernel)
  norm_num at h
  exact h

private theorem inner₀ :
    Bound V frame (branch 111000 111010 1) (E V/2) := by
  have h := piece V 111000 111010 1 24 12 1 (by decide) (by decide) (by decide)
    (by rw [Words.sizes]; decide +kernel)
    (by unfold Fits ternary C3; decide +kernel)
    (by unfold Fits Seven.sumModel; decide +kernel)
  rw [half_eq]
  norm_num at h
  exact h

private theorem inner₁ :
    Bound V frame (branch 111100 111110 1) (E V/2) := by
  have h := piece V 111100 111110 1 24 12 1 (by decide) (by decide) (by decide)
    (by rw [Words.sizes]; decide +kernel)
    (by unfold Fits ternary C3; decide +kernel)
    (by unfold Fits Seven.sumModel; decide +kernel)
  rw [half_eq]
  norm_num at h
  exact h

private def outer :=
  branch 111000 111010 1 ++ branch 111100 111110 1 ++ [111200]

private theorem marked : Bound V frame ([110000] ++ outer) (vP V) := by
  have hl := single V 110000 64 (by decide) (by rw [Words.sizes]; decide)
  have hr := single V 111200 6 (by decide) (by rw [Words.sizes]; decide)
  norm_num at hl hr
  have he : 0 < E V/2 := by linarith [(E_bounds V).1]
  have hf : Bound V frame outer (f V) :=
    three_node ternary he (by unfold Fits ternary C3; decide +kernel)
      (inner₀ V) (inner₁ V) hr
  exact sum_node (by norm_num : (0:ℝ) < 64) (by linarith [(f_bounds V).1] : 0 ≤ f V)
    (by unfold Fits Seven.sumModel; decide +kernel) hl hf

private theorem left :
    Bound V frame (branch 100000 101000 100 ++ ([110000] ++ outer)) (zP V) :=
  two_node ordered (by linarith [(ordinary_bounds V).1] : 0 < u V)
    (by unfold Fits ordered S2; decide +kernel) (left_ordinary V) (marked V)

private theorem right :
    Bound V frame (branch 200000 201000 100 ++ [210000]) (zM V) := by
  have hr := single V 210000 160 (by decide) (by rw [Words.sizes]; decide)
  norm_num at hr
  exact two_node ordered (by linarith [(ordinary_bounds V).1] : 0 < u V)
    (by unfold Fits ordered S2; decide +kernel) (right_ordinary V) hr

/-- The marked sides have different prices and all seven positions are charged once. -/
theorem seven : A V 12 (zP V) (zM V) ≤ capacity C3 ^ 7 := by
  have hc := single V 0 12 (by decide) (by rw [Words.sizes]; decide)
  norm_num at hc
  have h := three_node signed (by norm_num : (0:ℝ) < 12)
    (by unfold Fits signed Ak; decide +kernel) hc (left V) (right V)
  exact (finish h).trans (Seven.power_bound V 7)

end Shannon.Target.Nested
