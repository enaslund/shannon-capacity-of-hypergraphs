module

public import CompleteGraph.Endpoints
public import CompleteGraph.Lines.P2441
public import CompleteGraph.Lines.P2600
public import CompleteGraph.Lines.P2633
public import CompleteGraph.Lines.P2638
public import CompleteGraph.Lines.P2640
public import CompleteGraph.Lines.P2800

@[expose] public section

/-!
# The six supporting lines

The narrow changeover between P2638 and P2633 is at x = 0.18232.
Each endpoint comparison uses an upper bound for log 10 and for x^β.
-/

namespace Shannon.Complete.Growth
open Profiles

set_option maxHeartbeats 800000 in
theorem middle {x : ℝ} (h : 0.105 ≤ x) (u : x ≤ 0.315) :
    0.38027*x^β ≤ gain x := by
  rcases le_total x 0.151 with r|l
  · apply P2800.lower.segment (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ h r
    · linarith only [LogBounds.ten.2,e105]
    · linarith only [LogBounds.ten.2,e151]
  rcases le_total x 0.180 with r|l'
  · apply P2640.lower.segment (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ l r
    · linarith only [LogBounds.ten.2,e151]
    · linarith only [LogBounds.ten.2,e180]
  rcases le_total x 0.18232 with r|l
  · apply P2638.lower.segment (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ l' r
    · linarith only [LogBounds.ten.2,e180]
    · linarith only [LogBounds.ten.2,e18232]
  rcases le_total x 0.189 with r|l'
  · apply P2633.lower.segment (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ l r
    · linarith only [LogBounds.ten.2,e18232]
    · linarith only [LogBounds.ten.2,e189]
  rcases le_total x 0.225 with r|l
  · apply P2600.lower.segment (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ l' r
    · linarith only [LogBounds.ten.2,e189]
    · linarith only [LogBounds.ten.2,e225]
  apply P2441.lower.segment (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ _ l u
  · linarith only [LogBounds.ten.2,e225]
  · linarith only [LogBounds.ten.2,e315]

theorem envelope : Envelope 0.38027 0.315 := by
  intro x hx hu
  apply extend (a := 0.105) _ hx
  · linarith only [hu]
  intro y l r
  exact middle l (by linarith only [r])

end Shannon.Complete.Growth
