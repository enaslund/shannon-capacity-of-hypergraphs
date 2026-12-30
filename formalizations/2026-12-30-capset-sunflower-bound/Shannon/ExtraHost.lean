module

public import Shannon.BasisPrice
public import Shannon.ExtraTag

@[expose] public section

/-!
# The first pair of ordered positions

At paths 110 and 111 the second ordered position is fixed.
The first position distinguishes the extra tips from the translated
center. Their only new incidences use two copies of the same center.
The same argument covers the ordered and ternary weights on the host.
-/

noncomputable section
namespace Shannon.Axial.Extra
open Tensor Target Region Base
open scoped NNReal
open Words (crossing leaves bit)
open Step (block bitGraph)

private def pos (i : Fin 7) : Fin 2 := if i < 5 then 1 else 0

set_option maxHeartbeats 8000000
set_option maxRecDepth 5000

private theorem classes : ∀ i j k, S2 (pos i) (pos j) (pos k) →
    ∀ a ∈ pieces i, ∀ b ∈ pieces j, ∀ c ∈ pieces k,
      (crossing a b c = true ∨ (a=b ∧ b=c)) → admissible i j k := by
  unfold S2
  decide +kernel

private lemma project {i j k : Fin 7} {x y z : Letter}
    (hx : slice (pieces i) x) (hy : slice (pieces j) y) (hz : slice (pieces k) z)
    (h : S2 (pos i) (pos j) (pos k)) (e : (graph 1).val.H x y z) : admissible i j k := by
  obtain ⟨a,ha,_,hu,rfl⟩ := hx
  obtain ⟨b,hb,_,hv,rfl⟩ := hy
  obtain ⟨c,hc,_,hw,rfl⟩ := hz
  exact classes _ _ _ h _ ha _ hb _ hc
    ((Base.checked hu hv hw e.1 e.2).imp_right fun p => ⟨p.1,p.2.1⟩)

private theorem shifted : ∀ i : Fin 7, i ≥ 5 → ∀ r ∈ leaves, r.1 ∈ pieces i → ∀ w ∈ r.2,
    ∃ s ∈ leaves, s.1 ∈ [0,1] ∧ bit s.1 = bit r.1 ∧ ∃ y ∈ s.2,
      ∀ j, Base.point w j = move (2,0) (Base.point y) j := by decide +kernel

private lemma member {i : Fin 7} {x : Letter} (a : Shift) (h : slice (pieces i) x) :
    Base.member false (if i < 5 then 3 else 0) (a + if i < 5 then 0 else (2,0))
      (x.1,move a x.2) := by
  obtain ⟨l,hl,w,hw,rfl⟩ := h
  by_cases hi : i < 5
  · rw [ite_eq_left hi,ite_eq_left hi,add_zero]
    exact ⟨l,(show ∀ i : Fin 7, i < 5 → ∀ l ∈ pieces i, l ∈ labels false 3 0 by decide)
      _ hi _ hl,w,hw,rfl⟩
  · rw [ite_eq_right hi,ite_eq_right hi]
    obtain ⟨xs,hx,hw⟩ := hw
    obtain ⟨⟨m,ys⟩,hm,hd,he,y,hy,eq⟩ := shifted _ (le_of_not_gt hi) (l,xs) hx hl w hw
    refine ⟨m,hd,y,⟨ys,hm,hy⟩, Prod.ext he.symm ?_⟩
    change move a (Base.point w) = move (a+(2,0)) (Base.point y)
    rw [funext eq]
    funext j
    simp only [move,Prod.fst_add,Prod.snd_add]
    split_ifs <;> abel

variable {V : Global cap} {G : Graph} {R : Supports G} {p : Role → ℝ}
  {r b c m w h : ℝ}

structure Layout (R : Supports G) where
  read : G.val.Letter → Letter
  translate : Shift → G.val.Letter → G.val.Letter
  weak : ∀ a x y z, G.val.H (translate a x) (translate a y) (translate a z) → G.val.H x y z
  reads : ∀ x y z, G.val.H x y z → (graph 1).val.H (read x) (read y) (read z)
  mass : ∀ a x, G.val.mass (translate a x) = G.val.mass x
  part : ∀ a i d x, Base.member false i d ((read x).1,move a (read x).2) →
    R.part i d (translate a x)

variable (L : Layout R)
private def union (v u : ℝ) (a : Shift) (i : Fin 7)
    (x : (bitGraph v u G).val.Letter) :=
  ∃ y, Base.slice (pieces i) (L.read y) ∧ x = (pos i,(1 : Fin 2),L.translate a y)

private lemma union_price (x y : Contact V) (a : Shift) (i : Fin 7) {k : ℝ}
    (g : Has V (host G) (fun x => Base.slice (pieces i) (L.read x)) k) :
    Has V (host (bitGraph x.v y.v G)) (union L x.v y.v a i)
      ((if i < 5 then 1 else x.v)*k) := by
  have hx : 0 < x.v := x.vp
  refine g.scaled (by split <;> positivity) (fun z => (pos i,(1 : Fin 2),L.translate a z))
    (fun z h => ⟨z,h,rfl⟩) (fun _ _ _ _ _ _ h => ?_) ?_
  · exact L.weak _ _ _ _ h.2.2
  intro z _
  change (((Binary.sun x.v).val.mass (pos i) *
    ((Binary.sun y.v).val.mass (1 : Fin 2) * G.val.mass (L.translate a z)) : ℝ≥0) : ℝ) = _
  rw [L.mass]
  simp only [host,Binary.sun,Weighted.sun,pos]
  split <;> simp [Real.coe_toNNReal _ hx.le]

private theorem quoted (x y s : Contact V) (t : TritContact V)
    (A : ∀ i, Has V (host G) (fun z => Base.slice (pieces i) (L.read z))
      (![r,b,c,4,m,4,w] i)) (a : Shift) :
    Has V (host (bitGraph x.v y.v G)) (block x.v y.v R true 3 a [4,5])
      (value s t r (b+c) m (4*x.v) (w*x.v)) := by
  refine restored s t _ (union L x.v y.v a) ?_ ?_ ?_
  · rintro i j k _ _ _ ⟨z,hz,rfl⟩ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ e
    exact project hz hu hv e.1 (L.reads _ _ _ (L.weak _ _ _ _ e.2.2))
  · rintro i _ ⟨z,hz,rfl⟩
    have h := L.part a _ _ z (member a hz)
    by_cases hi : i < 5
    · rw [ite_eq_left hi,ite_eq_left hi] at h
      exact ⟨4,by decide,by simp [pos,hi]; rfl,h⟩
    · rw [ite_eq_right hi,ite_eq_right hi] at h
      exact ⟨5,by decide,by simp [pos,hi]; rfl,h⟩
  · intro i
    have h := union_price L x y a i (A i)
    fin_cases i <;> simpa [mul_comm] using h

theorem fit (hp : Priced R V p) (hc : V.val G ≤ h)
    (A : ∀ i, Has V (host G) (fun z => Base.slice (pieces i) (L.read z))
      (![r,b,c,4,m,4,w] i)) (x y s : Contact V) (t : TritContact V) :
    Fit V (h/(x.y*y.y)) (Step.priceWith V x.v y.v p
      (value s t r (b+c) m (4*x.v) (w*x.v))) := by
  refine ⟨_,_,Step.promoted x.v y.v R x.vp y.vp hp (quoted L x y s t A),?_⟩
  rw [Step.bitGraph,V.multiply (Binary.sun x.v) (Signed.product (Binary.sun y.v) G) _ rfl,
    V.multiply (Binary.sun y.v) G (Signed.product (Binary.sun y.v) G) rfl]
  change Binary.s V x.v * (Binary.s V y.v * V.val G) ≤ _
  rw [x.bill,y.bill,one_div,one_div,← mul_assoc,← mul_inv,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hc (mul_pos x.yp y.yp).le

def projected (v : ℝ) : Layout (Base.initial false v) where
  read := id
  translate a x := (x.1,move a x.2)
  weak a x y z e := by
    refine ⟨e.1,fun i => ?_⟩
    exact (show ∀ r s t u, C3 (r+u) (s+u) (t+u) → C3 r s t by
      unfold C3; decide) _ _ _ _ (e.2 i)
  reads _ _ _ e := e
  mass _ _ := rfl
  part _ _ _ _ h := h

def tilted (v : ℝ) : Layout (Basis.supports v) where
  read := Basis.project
  translate := Basis.translate
  weak := Basis.translate_weak
  reads _ _ _ h := ⟨Basis.binary h,h.2⟩
  mass a x := by
    have he : Basis.skew (Basis.translate a x) = Basis.skew x := by
      simp [Basis.skew,Basis.translate,move]
    change Basis.mass v _ = Basis.mass v _
    unfold Basis.mass Basis.first Basis.second
    rw [he]
    rfl
  part _ _ _ _ h := h

end Shannon.Axial.Extra
