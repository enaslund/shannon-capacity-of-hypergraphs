module

public import Shannon.RareRead

@[expose] public section

/-!
# Assembling the six-row selector for a line in a plane

Every arm adds the three-bit point class to a ternary quotient. Its
first two inputs are sums of two independent classes. The two arms
and the centre then enter one signed quotient. A final independent
summand keeps the six-bit point class, including its zero fibre.
-/

namespace Shannon.Layer.Active.Rare

open Tensor Target Flags
set_option backward.isDefEq.respectTransparency false

def branch (side : Bool) : List Path :=
  [D side] ++ (([B₀ side] ++ [Q side]) ++ ([R side] ++ [B₁ side]) ++ [T side])

def main : List Path := [C] ++ branch false ++ branch true

def FULL : List Path := main ++ [I]

set_option maxHeartbeats 4000000

private lemma left_ok : ∀ v, Fits (Layer.independent (Fin 2)) ![[B₀ v],[Q v]] := by
  unfold Fits Layer.independent
  decide +kernel

private lemma middle_ok : ∀ v, Fits (Layer.independent (Fin 2)) ![[R v],[B₁ v]] := by
  unfold Fits Layer.independent
  decide +kernel

private lemma ternary_ok : ∀ v,
    Fits ternary ![[B₀ v] ++ [Q v],[R v] ++ [B₁ v],[T v]] := by
  unfold Fits ternary C3
  decide +kernel

private lemma branch_ok : ∀ v,
    Fits (Layer.independent (Fin 2)) ![[D v],([B₀ v] ++ [Q v]) ++ ([R v] ++ [B₁ v]) ++ [T v]] := by
  unfold Fits Layer.independent
  decide +kernel

private lemma signed_ok : Fits signed ![[C],branch false,branch true] := by
  unfold Fits signed Ak
  decide +kernel

private lemma main_ok : Fits (Layer.independent (Fin 2)) ![main,[I]] := by
  unfold Fits Layer.independent
  decide +kernel

variable {E β : Type} [AddCommGroup E] [Module F E] [Finite E]
  {V : Global cap} {t : ℝ} {G : Model β} {s : Finset β} {L : β → Flag E} {w : β → ℝ}

private theorem arm (V : Global cap) (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i)
    (v : Bool) :
    Mass V G L s w (group (branch v))
      (Points.price V 3 0/64 + K V (3/32+Points.price V 5 0/2048) (5/32) (1/256)) := by
  have h₀ := plus h hw (left_ok v) (leafB₀ V h hw v) (leafQ V h hw v)
  have h₁ := plus h hw (middle_ok v) (leafR V h hw v) (leafB₁ V h hw v)
  rw [show (1:ℝ)/8+1/32 = 5/32 by norm_num] at h₁
  have hK := threeK h hw (ternary_ok v) h₀ h₁ (leafT V h hw v)
  exact plus h hw (branch_ok v) (leafD V h hw v) hK

theorem result (h : System 1 G L s) (hw : ∀ i, 0 ≤ w i) (ht : Uniform E V 1 t) :
    let b := Points.price V 3 0/64 + K V (3/32+Points.price V 5 0/2048) (5/32) (1/256)
    Mass V G L s w (group FULL) (A V (7/64) b b + Points.price V 6 t /4096) := by
  have hA := threeA h hw signed_ok (leafC V h hw) (arm V h hw false) (arm V h hw true)
  exact plus h hw main_ok hA (leafI h hw ht)

end Shannon.Layer.Active.Rare
