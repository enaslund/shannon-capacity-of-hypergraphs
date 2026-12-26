module

public import Shannon.AdmFullDef

@[expose] public section

/-!
# Soundness of the signed instruction set

Induct on the instruction list with the invariant that every form already
in the array is a minorant for the same valuation. Numerical anchors are
unrestricted. Bad references return the single-arm minorant.
-/
namespace Shannon.Adm.Full

open Tensor AdmCircuit Program Shannon.Adm.Cube

variable {V : Global adm} {f : Family} {b : Bank} {y : ℕ → ℝ}

def Preserves (V : Global adm) (y : ℕ → ℝ) : Prop :=
  ∀ (x : Hint) (tick i j : ℕ) (p : Tr Term),
    Supports V y p → Supports V y (changeForm x tick i j p)

lemma read_ok (hb : Good V y b) (i : ℕ) : Supports V y (readForm b i) :=
  choose_ok (fetch_ok hb _) _

set_option maxHeartbeats 600000 in
lemma action_ok (hf : Realized V f) (he : Preserves V (weights V f))
    (x : Hint) (hb : Good V (weights V f) b) (r : List ℕ) :
    Supports V (weights V f) (action x b r) := by
  unfold action
  split
  · exact basic_ok hf x
  · exact axis_ok
  · exact endpoint_ok hf x
  · dsimp only
    split
    next h => exact choose_ok (form_ok hf x h) _
    next => exact axis_ok
  · exact (select_ok hf x _).form
  · exact choose_ok (he x _ _ _ _ (read_ok hb _)) _
  · exact choose_ok (square_ok (weights_box V hf) (read_ok hb _) (read_ok hb _).swap
      (read_ok hb _) (swap_input (auxiliary_ok hf x _))) _
  · apply choose_ok
    apply Tree.mixed_propagate _ (auxiliary_ok hf x _) (auxiliary_ok hf x _)
      (fun _ => read_ok hb _) (weights_box V hf)
    split
    · exact nc_ok
    · exact a83_ok
  · exact axis_ok

lemma bank_ok (hf : Realized V f) (he : Preserves V (weights V f))
    (x : Hint) (hb : Good V (weights V f) b) (rs : List (List ℕ)) :
    Good V (weights V f) (bank x b rs) := by
  induction rs generalizing b with
  | nil => exact hb
  | cons r rs ih =>
    rw [bank]
    apply ih
    intro a ha
    rcases Array.mem_push.mp ha with ha|rfl
    · exact hb _ ha
    · exact action_ok hf he x hb r

lemma test_ok (hf : Realized V f) (x : Hint)
    (hb : Good V (weights V f) b) (r : List ℕ) :
    0 ≤ cost (costs (weights V f)) (test x b r) := by
  have hy := weights_box V hf
  unfold test
  split
  next i j w =>
    obtain ⟨_,_,a,b,_,_,ha,hb,_,hs⟩ := select_ok hf x i
    obtain ⟨u,v,_,_,hu,hv,_,_,hd,_⟩ := select_ok hf x j
    exact payable ((ha.prod hu).add (nn hy) (hb.prod hv))
      ((hs u v hu.1 hv.1).trans_eq hd) w
  next i j w =>
    have hi := fetch_ok hb i
    dsimp only
    split
    · obtain ⟨t,⟨ha,hb,hc⟩,ht⟩ := hi
      exact payable ha (ht.axis hb.1 hc.1) w
    split
    · obtain ⟨t,⟨ha,hb,hc⟩,ht⟩ := hi
      exact payable (hb.add (nn hy) hc) (ht.arms ha.1) w
    · exact hi.dot (auxiliary_ok hf x _) hy w
  · exact le_rfl

theorem sound (hf : Realized V f) (he : Preserves V (weights V f)) (s : List (List (List ℕ))) :
    0 ≤ cost (costs (weights V f)) (transcript s) := by
  apply collect_ok
  intro z
  unfold block
  split
  · exact collect_ok (test_ok hf _ (bank_ok hf he _ (by simp [Good]) _)) _
  · exact le_rfl

end Shannon.Adm.Full
