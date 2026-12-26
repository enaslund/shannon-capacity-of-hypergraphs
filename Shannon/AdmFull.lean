module

public import Shannon.LowerBounds
public import Shannon.AdmFullProgram
public import Shannon.AdmEvolution

@[expose] public section

/-!
# The signed two-arm lower bound

Choose a valuation tight at the unweighted two-arm target. All instructions
and all tested inputs use a single simultaneous family of ordinary and
directional contacts for this valuation.
-/
namespace Shannon.Adm

open Tensor AdmCircuit AdmEvolution

theorem Full.change_ok {V : Global adm} {f : Family} (hf : Realized V f) :
    Full.Preserves V (weights V f) := by
  intro x tick i j p hp
  obtain ⟨_,_,a,b,_,_,ha,hb,_,hs⟩ := Full.select_ok hf x i
  obtain ⟨u,v,_,_,hu,hv,_,_,hd,_⟩ := Full.select_ok hf x j
  exact evolve_ok tick (weights_box V hf) (Full.var_ok hf x 0) hu hv ha hb hd hs hp

/-- Charge all coordinates except the reciprocal of capacity. At that
coordinate use a neutral price of one. Only read as many floors as needed. -/
def billBits : Vec → ℚ
  | a :: u :: v :: w :: t =>
    let z := u :: v :: w :: t
    let b := (floorsAt 1 1).take z.length
    if 0 < w ∧ z.length ≤ b.length ∧ b.all (fun p => decide (0 < p.1 ∧ 0 < p.2))
    then -((a:ℚ) * D + worst b z) / (w * (D:ℚ)) else 0
  | _ => 0

def bits (s : List (List (List ℕ))) : ℚ := billBits (Full.transcript s)

private theorem bill_le {V : Global adm} {f : Family} (hf : Realized V f) (r : Vec)
    (hs : 0 ≤ cost (costs (weights V f)) r) :
    (billBits r : ℝ) ≤ rightBound (capacity (Ak 2)) := by
  have h0 : 0 ≤ rightBound (capacity (Ak 2)) :=
    div_nonneg (Real.log_nonneg (one_le_capacity (Ak_diag 2))) (Real.log_pos (by norm_num)).le
  unfold billBits
  split
  next a u v w t =>
    dsimp only
    split
    next ok =>
      let z := u :: v :: w :: t
      let b := (floorsAt 1 1).take z.length
      let y (i : ℕ) := if i = 2 then (1:ℝ) else weights V f i
      have hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1 := by
        intro i
        unfold y
        split
        · exact ⟨one_pos,le_rfl⟩
        · exact weights_box V hf _
      have hfloor (i n d : ℕ) (h : b[i]? = some (n,d)) : (n:ℝ)/d ≤ y i := by
        have hi := (List.getElem?_eq_some_iff.mp h).1
        have he : (floorsAt 1 1)[i]? = some (n,d) := by
          have hi' : i < (floorsAt 1 1).length := hi.trans_le (by simp only [b,List.length_take]; exact min_le_right _ _)
          rw [List.getElem?_eq_getElem hi']
          simpa only [b,List.getElem?_eq_getElem hi,List.getElem_take] using h
        unfold y
        split
        next e =>
          subst i
          change some (1,1) = some (n,d) at he
          cases he
          norm_num
        next e => exact weights_floor_at V hf i n d e he
      obtain ⟨hw,hlen,hp⟩ := ok
      simp only [List.all_eq_true, decide_eq_true_eq] at hp
      have h := penalty (z := z) hy hfloor hp hlen
      have eq : cost (costs (weights V f)) (a :: z) =
          a + cost (fun i => -rightBound (y i)) z + w * rightBound (capacity (Ak 2)) := by
        have htail : (fun i => -rightBound (y (i+1+1+1))) =
            (fun i => -rightBound (weights V f (i+1+1+1))) := by
          funext i
          exact congrArg (fun t => -rightBound t) (ite_eq_right (by omega))
        simp only [z, cost, costs, htail]
        simp [y, weights, rightBound, Real.log_inv]
        ring
      rw [eq] at hs
      push_cast
      rw [div_le_iff₀ (mul_pos (by exact_mod_cast hw : (0:ℝ) < w) dr)]
      change -((a:ℝ) * D + worst b z) ≤ _
      linarith only [h,mul_nonneg hs dr.le]
    next => simpa using h0
  next => simpa using h0

theorem bits_le (s : List (List (List ℕ))) : (bits s : ℝ) ≤ rightBound (capacity (Ak 2)) := by
  obtain ⟨V⟩ := global_exists adm
  obtain ⟨f,hf⟩ := contact_family V
  exact bill_le hf _ (Full.sound hf (Full.change_ok hf) s)

end Shannon.Adm
