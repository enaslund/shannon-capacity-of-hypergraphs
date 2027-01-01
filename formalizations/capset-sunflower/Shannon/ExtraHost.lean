module

public import Shannon.CrownPower
public import Shannon.BasisPrice

@[expose] public section

/-!
# Restoring an ordinary tip

Append one unit ordered position. Its doubled side puts the
incident centers into the one-tip graph while its singleton
side adds them to the marked vertices.
-/

noncomputable section
namespace Shannon.Axial.Extra
open Tensor Target Region
open scoped NNReal

variable {V : Global cap} {α ι : Type} [Fintype ι] {D : Host α}

private def permits (u : Option ι) (x : ι) : Prop := ∀ i, u = some i → x = i

private def select (a : ι → ℝ) (i : Option ι) :=
  match i with
  | none => (1 : ℝ)
  | some j => a j

private lemma tag (M : Model ι) {a : ι → ℝ} (h : ∀ i, 0 < a i) (hw : ∃ i, 0 < a i)
    (e : M.price V a = 1) (i : Option ι) :
    Has V (factor (M.graph a hw)) (permits i) (select a i) := by
  cases i with
  | none =>
    rw [M.eq V hw] at e
    exact ⟨zero_lt_one, _, e.ge,
      ⟨id, fun _ _ h => by contradiction, fun _ _ _ h => h, fun _ => rfl⟩⟩
  | some i =>
    exact point (x := i) (fun _ he => Option.some.inj he) (h i) (Real.coe_toNNReal _ (h i).le)

/-- The first four labels are the other ordinary sites, the two endpoint
classes and the extra tip. The last three are the marked sites, the
incident centers and all other centers. -/
def admissible (i j k : Fin 7) : Bool :=
  (i == j && j == k) ||
  (i ≤ 4 && j ≤ 4 && k ≤ 4 &&
    (([i, j, k].count 4 == 1) || (1 ∈ [i, j, k] && 2 ∈ [i, j, k] && 3 ∈ [i, j, k]))) ||
  ([i, j, k].count 5 == 2 && 3 ∈ [i, j, k])

private abbrev Label := Fin 8
private def base : Label → Fin 7 := ![0, 1, 2, 3, 4, 5, 5, 6]
private def tagBit : Label → Option (Fin 2) :=
    ![none, none, none, some 0, none, some 0, some 1, none]

private def reads (i j k : Label) : Bool :=
  admissible (base i) (base j) (base k) &&
  match tagBit i, tagBit j, tagBit k with
  | some x, some y, some z => x.val + y.val + z.val != 2
  | _, _, _ => true

variable (s : Contact V)
private def leftTag := ordered.graph ![s.x, s.y] ⟨0, s.xp⟩

private def tagged (P : Fin 7 → α → Prop)
    (test : ∀ i j k x y z, P i x → P j y → P k z → D.H x y z → admissible i j k) :
    Pattern (prod D (factor (leftTag s))) Label where
  part i x := P (base i) x.1 ∧ permits (tagBit i) x.2
  reads := reads
  test := by
    intro i j k x y z h g f r
    unfold reads
    simp only [test _ _ _ _ _ _ h.1 g.1 f.1 r.1, true_and, Bool.and_eq_true]
    split
    next a b c ha hb hc =>
      rw [← h.2 _ ha, ← g.2 _ hb, ← f.2 _ hc]
      exact bne_iff_ne.mpr r.2
    · rfl

def value (r a b m z w : ℝ) :=
  S V (r + Layer.Crown.Q V a b (z * s.x) (4 * s.x)) (m + z * s.y) + w

private def tagLabels : Fin 4 → Label := ![1, 2, 5, 3]

private theorem legal : ∀ i j k, reads (tagLabels i) (tagLabels j) (tagLabels k) →
    Layer.Crown.test i j k := by decide +kernel

theorem restored (G : Graph) (P : Fin 7 → G.val.Letter → Prop)
    (test : ∀ i j k x y z, P i x → P j y → P k z → G.val.H x y z → admissible i j k)
    {p : G.val.Letter → Prop} (sub : ∀ i x, P i x → p x)
    {r a b m z w : ℝ} (A : ∀ i, Has V (host G) (P i) (![r, a, b, 4, m, z, w] i)) :
    Has V (host G) p (value s r a b m z w) := by
  let F := tagged (D := host G) s P test
  have hf : F.reads = reads := rfl
  have each (i : Label) : F.Priced V [i]
      (![r, a, b, 4, m, z, w] (base i) * select ![s.x, s.y] (tagBit i)) := by
    have l := tag ordered (a := ![s.x, s.y])
      (by intro j; fin_cases j; exact s.xp; exact s.yp) ⟨0, s.xp⟩ s.unit (tagBit i)
    exact F.leaf i ((A (base i)).product l)
  have u := each 0
  have d := each 4
  have f := each 7
  simp [base, tagBit, select] at u d f
  have k : F.Priced V [1, 2, 5, 3] (Layer.Crown.Q V a b (z * s.x) (4 * s.x)) := by
    refine combine (prod (host G) (factor (leftTag s)))
      (fun x => ⟨G.val.diag _, (leftTag s).val.diag _⟩) Layer.Crown.tip
      (P := fun i => F.part (tagLabels i)) (w := ![a, b, z * s.x, 4 * s.x]) ?_ ?_ ?_
    · intro i
      have e := each (tagLabels i)
      fin_cases i <;> simpa [tagLabels, Pattern.Priced, base, tagBit, select] using e
    · intro i x hx
      exact ⟨tagLabels i, (show ∀ i, tagLabels i ∈ [1, 2, 5, 3] by decide) _, hx⟩
    · intro i j k x y z hx hy hz e
      exact legal _ _ _ (F.test hx hy hz e)
  have y := u.join k false (by unfold Pattern.fits; rw [hf]; decide +kernel)
  have m' := d.join (each 6) false (by unfold Pattern.fits; rw [hf]; decide)
  have l := y.join m' true (by unfold Pattern.fits; rw [hf]; decide +kernel)
  have q := l.join f false (by unfold Pattern.fits; rw [hf]; decide +kernel)
  have h := Has.cancel (p := p) (leftTag s) q
    (by rintro x ⟨j, _, hx⟩; exact sub _ _ hx.1) G.val.diag (fun _ _ => NNReal.coe_nonneg _)
  have he : V.val (leftTag s) = 1 := (ordered.eq V ⟨0, s.xp⟩).symm.trans s.unit
  rw [he, div_one] at h
  exact h

end Shannon.Axial.Extra

/-!
## The first pair of ordered positions

At paths 110 and 111 the second ordered position is fixed.
The first position distinguishes the extra tips from the translated
center. Their only new incidences use two copies of the same center.
The same argument covers the ordered and ternary weights on the host.
-/

namespace Shannon.Axial.Extra
open Tensor Target Region Base
open scoped NNReal
open Words (crossing leaves bit)
open Step (block bitGraph)

private def pos (i : Fin 7) : Fin 2 := if i < 5 then 1 else 0

private theorem classes : ∀ i j k, S2 (pos i) (pos j) (pos k) →
    ∀ a ∈ pieces i, ∀ b ∈ pieces j, ∀ c ∈ pieces k,
      (crossing a b c = true ∨ (a = b ∧ b = c)) → admissible i j k := by
  unfold S2
  decide +kernel

private lemma project {i j k : Fin 7} {x y z : Letter}
    (hx : slice (pieces i) x) (hy : slice (pieces j) y) (hz : slice (pieces k) z)
    (h : S2 (pos i) (pos j) (pos k)) (e : (graph 1).val.H x y z) : admissible i j k := by
  obtain ⟨a, ha, _, hu, rfl⟩ := hx
  obtain ⟨b, hb, _, hv, rfl⟩ := hy
  obtain ⟨c, hc, _, hw, rfl⟩ := hz
  exact classes _ _ _ h _ ha _ hb _ hc
    ((Base.checked hu hv hw e.1 e.2).imp_right fun p => ⟨p.1, p.2.1⟩)

private theorem shifted : ∀ i : Fin 7, i ≥ 5 → ∀ r ∈ leaves, r.1 ∈ pieces i → ∀ w ∈ r.2,
    ∃ s ∈ leaves, s.1 ∈ [0, 1] ∧ bit s.1 = bit r.1 ∧ ∃ y ∈ s.2,
      ∀ j, Base.point w j = move (2, 0) (Base.point y) j := by decide +kernel

private lemma member {i : Fin 7} {x : Letter} (a : Shift) (h : slice (pieces i) x) :
    Base.member (if i < 5 then 3 else 0) (a + if i < 5 then 0 else (2, 0))
      (x.1, move a x.2) := by
  obtain ⟨l, hl, w, hw, rfl⟩ := h
  by_cases hi : i < 5
  · rw [ite_eq_left hi, ite_eq_left hi, add_zero]
    exact ⟨l, (show ∀ i : Fin 7, i < 5 → ∀ l ∈ pieces i, l ∈ labels 3 0 by decide)
      _ hi _ hl, w, hw, rfl⟩
  · rw [ite_eq_right hi, ite_eq_right hi]
    obtain ⟨xs, hx, hw⟩ := hw
    obtain ⟨⟨m, ys⟩, hm, hd, he, y, hy, eq⟩ := shifted _ (le_of_not_gt hi) (l, xs) hx hl w hw
    refine ⟨m, hd, y, ⟨ys, hm, hy⟩, Prod.ext he.symm ?_⟩
    change move a (Base.point w) = move (a + (2, 0)) (Base.point y)
    rw [funext eq]
    funext j
    simp only [move, Prod.fst_add, Prod.snd_add]
    split_ifs <;> abel

variable {V : Global cap} {G : Graph} {R : Supports G} {p : Role → ℝ}
  {r b c m w h : ℝ}

structure Layout (R : Supports G) where
  read : G.val.Letter → Letter
  translate : Shift → G.val.Letter → G.val.Letter
  weak : ∀ a x y z, G.val.H (translate a x) (translate a y) (translate a z) → G.val.H x y z
  reads : ∀ x y z, G.val.H x y z → (graph 1).val.H (read x) (read y) (read z)
  mass : ∀ a x, G.val.mass (translate a x) = G.val.mass x
  part : ∀ a i d x, Base.member i d ((read x).1, move a (read x).2) →
    R.part i d (translate a x)

variable (L : Layout R)
private def union (v u : ℝ) (a : Shift) (i : Fin 7)
    (x : (bitGraph v u G).val.Letter) :=
  ∃ y, Base.slice (pieces i) (L.read y) ∧ x = (pos i, (1 : Fin 2), L.translate a y)

private lemma union_price (x y : Contact V) (a : Shift) (i : Fin 7) {k : ℝ}
    (g : Has V (host G) (fun x => Base.slice (pieces i) (L.read x)) k) :
    Has V (host (bitGraph x.v y.v G)) (union L x.v y.v a i)
      ((if i < 5 then 1 else x.v) * k) := by
  have hx : 0 < x.v := x.vp
  refine g.scaled (by split <;> positivity) (fun z => (pos i, (1 : Fin 2), L.translate a z))
    (fun z h => ⟨z, h, rfl⟩) (fun _ _ _ _ _ _ h => ?_) ?_
  · exact L.weak _ _ _ _ h.2.2
  intro z _
  change (((Binary.sun x.v).val.mass (pos i) *
    ((Binary.sun y.v).val.mass (1 : Fin 2) * G.val.mass (L.translate a z)) : ℝ≥0) : ℝ) = _
  rw [L.mass]
  simp only [host, Binary.sun, Weighted.sun, pos]
  split <;> simp [Real.coe_toNNReal _ hx.le]

private theorem quoted (x y s : Contact V)
    (A : ∀ i, Has V (host G) (fun z => Base.slice (pieces i) (L.read z))
      (![r, b, c, 4, m, 4, w] i)) (a : Shift) :
    Has V (host (bitGraph x.v y.v G)) (block x.v y.v R true 3 a [4, 5])
      (value s r b c m (4 * x.v) (w * x.v)) := by
  refine restored s _ (union L x.v y.v a) ?_ ?_ ?_
  · rintro i j k _ _ _ ⟨z, hz, rfl⟩ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ e
    exact project hz hu hv e.1 (L.reads _ _ _ (L.weak _ _ _ _ e.2.2))
  · rintro i _ ⟨z, hz, rfl⟩
    have h := L.part a _ _ z (member a hz)
    by_cases hi : i < 5
    · rw [ite_eq_left hi, ite_eq_left hi] at h
      exact ⟨4, by decide, by simp [pos, hi]; rfl, h⟩
    · rw [ite_eq_right hi, ite_eq_right hi] at h
      exact ⟨5, by decide, by simp [pos, hi]; rfl, h⟩
  · intro i
    have h := union_price L x y a i (A i)
    fin_cases i <;> simpa [mul_comm] using h

theorem fit (hp : Priced R V p) (hc : V.val G ≤ h)
    (A : ∀ i, Has V (host G) (fun z => Base.slice (pieces i) (L.read z))
      (![r, b, c, 4, m, 4, w] i)) (x y s : Contact V) :
    Fit V (h / (x.y * y.y)) (Step.priceWith V x.v y.v p
      (value s r b c m (4 * x.v) (w * x.v))) := by
  refine ⟨_, _, Step.promoted x.v y.v R x.vp y.vp hp (quoted L x y s A), ?_⟩
  rw [Step.bitGraph, V.multiply (Binary.sun x.v) (Signed.product (Binary.sun y.v) G) _ rfl,
    V.multiply (Binary.sun y.v) G (Signed.product (Binary.sun y.v) G) rfl]
  change Binary.s V x.v * (Binary.s V y.v * V.val G) ≤ _
  rw [x.bill, y.bill, one_div, one_div, ← mul_assoc, ← mul_inv, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hc (mul_pos x.yp y.yp).le

def projected (v : ℝ) : Layout (Base.initial v) where
  read := id
  translate a x := (x.1, move a x.2)
  weak a x y z e := by
    refine ⟨e.1, fun i => ?_⟩
    exact (show ∀ r s t u, C3 (r + u) (s + u) (t + u) → C3 r s t by
      unfold C3; decide) _ _ _ _ (e.2 i)
  reads _ _ _ e := e
  mass _ _ := rfl
  part _ _ _ _ h := h

def tilted (v : ℝ) : Layout (Basis.supports v) where
  read := Basis.project
  translate := Basis.translate
  weak := Basis.translate_weak
  reads _ _ _ h := ⟨Basis.binary h, h.2⟩
  mass a x := by
    have he : Basis.skew (Basis.translate a x) = Basis.skew x := by
      simp [Basis.skew, Basis.translate, move]
    change Basis.mass v _ = Basis.mass v _
    unfold Basis.mass Basis.first Basis.second
    rw [he]
    rfl
  part _ _ _ _ h := h

end Shannon.Axial.Extra
