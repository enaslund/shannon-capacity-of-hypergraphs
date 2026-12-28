module

public import Shannon.ThreeBits

@[expose] public section

/-!
# Splitting the seven-position product at the empty zero set

Words are listed as masks of ones. Keep the 49 nonempty zero sets
of the original construction in one arm. Put a second disjoint
family of 58 words in the other arm. A weak triple through the central
word 127 must have its other words equal. The same check also verifies
all the signed, ordered and disjoint splits inside the two arms.
-/

namespace Shannon.Axial.Residual
open Schedule Tensor Target

def masks : Fin 26 → List ℕ :=
  ![[63,95,111,119,123,125,126],[5,9,10,18,20],[32],[39,46,51,57,60,101,105,106,114,116],
    [3,6,12,17,24],[64],[75,77,85,86,90,99,102,108,113,120],[127],[71,78,83,89,92],
    [43,45,53,54,58],[124,122,118,110,94,62],[0],[112,104,84,74,70,50,44,38,28,26],
    [100,98,88,82,76,56,52,42,22,14],[121,117,109,93,61],[97,81,41,21,13],
    [73,69,49,37,25],[19,11],[67],[35],[115,107,59],[91],[23,15],[31],[103,87,47],[79,55]]

def leaf (i : Fin 26) := Seeds.row [] (masks i)

def primary := triple (leaf 0)
  (merge true (leaf 1) (merge false (leaf 8) (merge true (leaf 2) (leaf 3))))
  (merge true (leaf 4) (merge false (leaf 9) (merge true (leaf 5) (leaf 6))))

def paths : Fin 4 → List Seeds.Entry := ![leaf 10,leaf 11,leaf 12,leaf 13]

def high :=
  (List.finRange 4).flatMap fun i => (paths i).map (Seeds.prepend (.shell i))

def segment : Model (Fin 3) := ⟨Seeds.segment, fun _ => .inl ⟨rfl,rfl⟩⟩

def groups : Fin 3 → List Seeds.Entry := ![leaf 22,leaf 23,leaf 24]

def six :=
  (List.finRange 3).flatMap fun i => (groups i).map (Seeds.prepend (.segment i))

def low := merge true
  (merge true (merge true (leaf 17) (leaf 18)) (merge false (merge true (leaf 19) (leaf 20)) (leaf 21)))
  (merge true six (leaf 25))

def secondary := merge true high (merge true (triple (leaf 14) (leaf 15) (leaf 16)) low)

set_option maxHeartbeats 34000000 in
private theorem check_primary : Seeds.Projects 7 primary :=
  Seeds.check_sound (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 34000000 in
private theorem check_secondary : Seeds.Projects 7 secondary :=
  Seeds.check_sound (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 7500000 in
theorem checked : Seeds.Projects 7 (triple (leaf 7) secondary primary) :=
  project_triple (by decide +kernel) (Seeds.check_sound (by decide +kernel) (by decide +kernel))
    check_secondary check_primary

noncomputable section
open scoped NNReal

def ratios (a t s : ℝ) (i : ℕ) := if i < 5 then a else if i = 5 then t else s

def masses (a t s : ℝ) : Fin 26 → ℝ :=
  let y := a*(t+s)
  let m := 2*a^4+3*a^3*(t+s)+2*a^2*(t*s)
  ![5*a+t+s, 5*a^3*t*s, a^5*s, 5*a^2*s+5*a^3,
    5*a^3*s*t, a^5*t, 5*a^2*t+5*a^3, 1, 5*a^2*t, 5*a^2*s,
    4*a^2+y, a^5*(t*s), m, m, 3*a^2+y,
    a^4+a^3*(t+s)+2*a^2*(t*s), 2*a^3*(t+s)+a^2*(t*s),
    2*a^2*(t*s), a^3*t, a^3*s, a*s+2*a^2, a*t, 2*a*(t*s), t*s, y+a^2, y]

set_option maxHeartbeats 6000000 in
private theorem mass (a t s : ℝ) (i : Fin 26) :
    rowMass (ratios a t s) (masks i) = masses a t s i := by
  fin_cases i <;>
    norm_num [masses,rowMass,masks,Schedule.weight,Finset.prod_range_succ,ratios,Nat.testBit,
      -mul_eq_mul_right_iff,-mul_eq_mul_left_iff] <;> ring

variable {T : Graph} (V : Global T)

def segmentCost (a b c : ℝ) := segment.price V ![a,b,c]

/-- In one more ordered position, keep (A,1),(C,0) in the doubled branch
and (C,1),(B,0) in the other. Each pair is independent. -/
theorem segment_bound {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) :
    S V (a + c*x) (c + b*x) ≤ segmentCost V a b c * Binary.s V x := by
  let w : Fin 3 → ℝ := ![a,b,c]
  let X := segment.graph w ⟨0,ha⟩
  let Y := Signed.product X (Binary.sun x)
  let cell : Fin 4 → Fin 3 × Fin 2 := ![(0,1),(2,0),(2,1),(1,0)]
  let p (n : ℕ) := Seeds.row [] [n]
  let es := merge true (merge false (p 0) (p 1)) (merge false (p 2) (p 3))
  let wt := fun n : ℕ => (![a,c*x,c,b*x] : Fin 4 → ℝ) (Fin.ofNat _ n)
  have pos (n : ℕ) : 0 < wt n := by
    unfold wt
    generalize Fin.ofNat 4 n = i
    fin_cases i <;> simp <;> positivity
  have t (n : ℕ) : priced V wt (p n) (wt n) := by
    simpa [p] using price_row V [n] pos (by simp) (by simp)
  have h : priced V wt es (S V (a+c*x) (c+b*x)) :=
    ((t 0).add (t 1)).ordered ((t 2).add (t 3))
  rw [segmentCost,segment.eq V (w := w) ⟨0,ha⟩,Binary.s,← V.multiply X _ Y rfl]
  refine Region.Has.bound h _ (fun e => cell (Fin.ofNat _ e.1)) ?_ ?_
  · have check : ∀ i ∈ es, ∀ j ∈ es, ∀ k ∈ es,
        let f := fun e : Seeds.Entry => cell (Fin.ofNat 4 e.1)
        Seeds.segment (f i).1 (f j).1 (f k).1 → S2 (f i).2 (f j).2 (f k).2 →
          Seeds.compatible i j k := by
      dsimp only
      unfold Seeds.segment S2 Seeds.compatible
      decide +kernel
    exact fun i j k hi hj hk h => check i hi j hj k hk h.1 h.2
  · intro e _
    change (((w (cell (Fin.ofNat _ e.1)).1).toNNReal *
      (if (cell (Fin.ofNat _ e.1)).2 = 0 then x.toNNReal else 1) : ℝ≥0) : ℝ) = wt e.1
    unfold wt
    generalize Fin.ofNat 4 e.1 = i
    fin_cases i <;> simp [w,cell,Real.coe_toNNReal _ ha.le, Real.coe_toNNReal _ hb.le,
      Real.coe_toNNReal _ hc.le,Real.coe_toNNReal _ hx.le]

def side (a t s : ℝ) :=
  S V (5*a^3*t*s) (5*a^2*t+S V (a^5*s) (5*a^2*s+5*a^3))

def main (a t s : ℝ) := A V (5*a+t+s) (side V a t s) (side V a s t)

def spare (a t s : ℝ) :=
  let y := a*(t+s)
  let m := 2*a^4+3*a^3*(t+s)+2*a^2*(t*s)
  let h := shellCost V (4*a^2+y) (a^5*(t*s)) m
  let k := A V (3*a^2+y) (a^4+a^3*(t+s)+2*a^2*(t*s)) (2*a^3*(t+s)+a^2*(t*s))
  let l := S V (S V (2*a^2*(t*s)) (a^3*t)) (S V (a^3*s) (a*s+2*a^2)+a*t)
  let r := S V (segmentCost V (2*a*(t*s)) (t*s) (y+a^2)) y
  S V h (S V k (S V l r))

theorem bound {a t s : ℝ} (ha : 0 < a) (ht : 0 < t) (hs : 0 < s) :
    A V 1 (spare V a t s) (main V a t s) ≤ Binary.s V a ^ 5 * Binary.s V t * Binary.s V s := by
  have hv (i) : 0 < ratios a t s i := by unfold ratios; split_ifs <;> assumption
  have valid : ∀ i, masks i ≠ [] ∧ (masks i).Nodup := by decide +kernel
  have p (i : Fin 26) : priced V (cubeWeight 7 (ratios a t s)) (leaf i) (masses a t s i) := by
    rw [← mass,rowMass,weight_eq]
    exact price_row V _ (cube_pos _ _ hv) (valid i).1 (valid i).2
  have h := (p 0).triple ((p 1).ordered ((p 8).add ((p 2).ordered (p 3))))
    ((p 4).ordered ((p 9).add ((p 5).ordered (p 6))))
  let y := a*(t+s)
  let m := 2*a^4+3*a^3*(t+s)+2*a^2*(t*s)
  have H : priced V (cubeWeight 7 (ratios a t s)) high
      (shellCost V (4*a^2+y) (a^5*(t*s)) m) := by
    refine priced.node shell .shell (fun h => Seeds.four_roles h) paths _
      ![4*a^2+y,a^5*(t*s),m,m] ?_ ?_
    · intro i e he
      exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map_of_mem he⟩
    · intro i
      fin_cases i
      · exact p 10
      · exact p 11
      · exact p 12
      · exact p 13
  have G : priced V (cubeWeight 7 (ratios a t s)) six
      (segmentCost V (2*a*(t*s)) (t*s) (y+a^2)) := by
    refine priced.node segment .segment (fun h => Seeds.segment_roles h) groups _
      ![2*a*(t*s),t*s,y+a^2] ?_ ?_
    · intro i e he
      exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map_of_mem he⟩
    · intro i
      fin_cases i
      · exact p 22
      · exact p 23
      · exact p 24
  have L := (((p 17).ordered (p 18)).ordered (((p 19).ordered (p 20)).add (p 21))).ordered
    (G.ordered (p 25))
  have r := H.ordered (((p 14).triple (p 15) (p 16)).ordered L)
  have e : (∏ i ∈ Finset.range 7, Binary.s V (ratios a t s i)) =
      Binary.s V a ^ 5 * Binary.s V t * Binary.s V s := by
    norm_num [Finset.prod_range_succ,ratios,-mul_eq_mul_right_iff,-mul_eq_mul_left_iff]
    ring
  rw [← e]
  exact ((p 7).triple r h).cube hv checked

end
end Shannon.Axial.Residual
