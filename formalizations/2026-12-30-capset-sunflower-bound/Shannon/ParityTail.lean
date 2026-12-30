module

public import Shannon.ParityShift

@[expose] public section

/-!
# Ordered pairs after a limiting comparison

The six arms use just three prices. The punctured arm is needed for
the first reading of the pair, while the intact arm is still available
at the inner split. The two ordered positions may have different
weights. We pay for them at their common physical cost.
-/

noncomputable section
namespace Shannon.Parity.Shift
open Tensor Target Axial Filter
open scoped Topology

structure Active (V : Global cap) (c h p q u : ℝ) : Prop where
  pos : 0 < c
  odd : 0 < p
  cut : 0 < q
  full : 0 < u
  limit : ∃ H P Q U : ℕ → ℝ, Tendsto H atTop (𝓝 (h/c)) ∧ Tendsto P atTop (𝓝 (p/c)) ∧
    Tendsto Q atTop (𝓝 (q/c)) ∧ Tendsto U atTop (𝓝 (u/c)) ∧
    ∀ᶠ n in atTop, Fit V (H n) (arms 1 (P n) (Q n) (U n))

variable {V : Global cap} {D : Board} {J L : Mask} {w l : ℕ} {B : Block}
  {c h p q u : ℝ}

theorem beginPairs (X : Claim V D w B J 1 l p) (Z : Hole V D w B J L 2 l q)
    (Y : Claim V D w B J 2 l u) : Active V (B.q^l) (bill V D J) p q u := by
  obtain ⟨f,hf,F⟩ := X.limit
  obtain ⟨g,hg,G⟩ := Z.limit
  obtain ⟨r,hr,R⟩ := Y.limit
  refine ⟨pow_pos B.pos l,X.pos,Z.pos,Y.pos,
    fun n => bill V D J * ((S V (B.ratio V n) 1)^n)^l,f,g,r,?_,hf,hg,hr,?_⟩
  · rw [div_eq_mul_inv,← inv_pow]
    exact ((B.cost V).pow l).const_mul _
  filter_upwards [F,G,R,eventually_gt_atTop 0] with n a b e hn
  have marks : Marked (pad w D (B.ratio V n)) (span w J (l*n)) L := by
    refine ⟨fun _ t => Finset.mem_union.mpr (Or.inl (Z.marked.inc t)),?_⟩
    intro i hi
    rw [pad,ite_eq_left (X.small _ (Z.marked.inc hi))]
    exact Z.marked.unit _ hi
  have t := start marks Z.size a b e
  rw [Block.ratio,pad_bill V D X.small (mul_pos (B.step_pos hn) (width_pos V)),pow_mul'] at t
  exact t

private lemma arm_limit {a b d e : ℝ} {A B D E : ℕ → ℝ}
    (x y : Axial.Contact V) (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (f : Tendsto A atTop (𝓝 (a/c))) (g : Tendsto B atTop (𝓝 (b/c)))
    (r : Tendsto D atTop (𝓝 (d/c))) (s : Tendsto E atTop (𝓝 (e/c))) :
    Tendsto (fun n => Step.arm V x.v y.v 1 (A n) (B n) (D n) (E n)) atTop
      (𝓝 (Step.arm V x.v y.v c a b d e / c)) := by
  have hx := x.vp
  have h₁ := add_pos hb (mul_pos hx hc)
  have h₂ := add_pos he (mul_pos hx hc)
  simp only [Step.arm,mul_one]
  exact scaled_S hc
    (scaled_mul y.v (scaled_S hc (scaled_mul x.v f) (scaled_add x.v hc g) (mul_pos hx ha) h₁))
    (scaled_S hc (scaled_mul x.v r) (scaled_add x.v hc s) (mul_pos hx hd) h₂)
    (mul_pos y.vp (sp V h₁)) (sp V h₂)

theorem Active.step (t : Active V c h p q u) (x y : Axial.Contact V) :
    Active V c (h/(x.y*y.y))
      (Step.arm V x.v y.v c p u q p)
      (Step.arm V y.v x.v c q p p q)
      (Step.arm V y.v x.v c q p p u) := by
  obtain ⟨H,P,Q,U,hh,hp,hq,hu,f⟩ := t.limit
  refine ⟨t.pos,sp V (sp V (add_pos t.odd (mul_pos x.vp t.pos))),
    sp V (sp V (add_pos t.cut (mul_pos y.vp t.pos))),
    sp V (sp V (add_pos t.full (mul_pos y.vp t.pos))),fun n => H n/(x.y*y.y),_,_,_,?_,
    arm_limit x y t.pos t.odd t.full t.cut t.odd hp hu hq hp,
    arm_limit y x t.pos t.cut t.odd t.odd t.cut hq hp hp hq,
    arm_limit y x t.pos t.cut t.odd t.odd t.full hq hp hp hu,?_⟩
  · rw [div_right_comm]
    exact hh.div_const _
  filter_upwards [f] with n hn
  have a := hn.step x y
  have eq : Step.price V x.v y.v (arms 1 (P n) (Q n) (U n)) =
      arms 1 (Step.arm V x.v y.v 1 (P n) (U n) (Q n) (P n))
        (Step.arm V y.v x.v 1 (Q n) (P n) (P n) (Q n))
        (Step.arm V y.v x.v 1 (Q n) (P n) (P n) (U n)) := by
    funext i
    fin_cases i <;> rfl
  rw [eq] at a
  exact a

theorem Active.close (t : Active V c h p q u) : (p+q)/2+c*tail V ≤ h := by
  obtain ⟨H,P,Q,U,hh,hp,hq,_,f⟩ := t.limit
  have e := le_of_tendsto_of_tendsto (((hp.add hq).div_const 2).add_const (tail V)) hh (by
    filter_upwards [f] with n hn
    have s := hn.close
    change (P n + Q n)/2 + 1*tail V ≤ H n at s
    rwa [one_mul] at s)
  have hc := t.pos
  field_simp at e
  linarith only [e]

end Shannon.Parity.Shift
