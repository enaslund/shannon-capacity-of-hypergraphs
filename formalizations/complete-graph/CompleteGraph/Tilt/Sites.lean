module

public import CompleteGraph.Tilt.Program

@[expose] public section

/-!
# Costs of the input positions

The blank always has weight one. Dividing the shell weights by 6t
leaves 1, t⁵/6, 10t²/6 and 10t²/6. All contact positions and both
orientations use the same normalization as FlowerSites.
-/

namespace Shannon.Complete.Tilt
open Tensor Target Flower Flower.Wide Flower.Stream

open Flower.Wide.Product Flower.Wide.Parity Region Adm.Partition

def chooseSite (b : Book) : ℕ → Site
  | 0 => site .bin ![b.point 7,1] (b.inv 3)
  | 1 =>
    let u := b.point 7
    site .shell ![1,Quote.ratio 1 6*u^5,Quote.ratio 10 6*u^2,Quote.ratio 10 6*u^2]
      (6*u*b.inv 0)
  | k => select b k

variable {b : Book} (M : Frame b)

def Usable (a : Site) (w : Fin 4 → ℝ) (p : ℝ) :=
  w 0 = 1 ∧ (∀ d, M.L (a.value d) (w d)) ∧ 0 < p ∧ M.L a.refund p⁻¹ ∧
  Costs M.V (⟨relation a.kind,w⟩ : Host (Fin 4)) p

private lemma make {g : Kind} {v : g.Index → Quote} {x : g.Index → ℝ}
    {r : Quote} {p : ℝ} (h : ∀ j, M.L (v j) (x j)) (he : x (index g 0) = 1)
    (hp : 0 < p) (hr : M.L r p⁻¹) (hu : g.model.price M.V x ≤ p) :
    ∃ w p, Usable M (site g v r) w p := by
  obtain ⟨X,hX,t⟩ := ground_cost M.V g.model (fun i => (h i).nonneg)
    ⟨index g 0,he.symm ▸ one_pos⟩
  exact ⟨x ∘ index g,p,he,fun _ => h _,hp,hr,
    (show Costs _ _ p from ⟨X,hX.trans hu,t⟩).map (D := ground g.model x)
      (index g) (fun _ _ _ => id) (fun _ => rfl)⟩


private lemma ordinary :
    ∃ w p, Usable M (chooseSite b 0) w p ∧ w 1 = M.t := by
  let f : Fin 2 → ℝ := ![M.t,1]
  have hf : ∀ i, 0 ≤ f i := by
    intro i
    fin_cases i
    · exact M.tpos.le
    · exact zero_le_one
  let w := f ∘ index .bin
  have h := ground_cost M.V ordered hf ⟨1,one_pos⟩
  refine ⟨w,S M.V M.t 1,⟨rfl,?_,one_pos.trans_le M.lowerS,
    M.inverse 3,h.map (E := ⟨relation .bin,w⟩) (index .bin) (fun _ _ _ => id) (fun _ => rfl)⟩,rfl⟩
  intro d
  fin_cases d
  · exact M.one
  · exact M.mark
  · exact M.mark
  · exact M.mark

private lemma marked : ∃ w p, Usable M (chooseSite b 1) w p := by
  let t := M.t
  have ht : 0 < t := M.tpos
  let u : Fin 4 → ℝ := ![6*t,t^6,10*t^3,10*t^3]
  have hp := one_pos.trans_le (bounds M.V M.low M.high).1
  have hz : 0 < 6*t := by positivity
  refine make M (g := .shell) (x := fun j => (6*t)⁻¹*u j)
    (p := (6*t)⁻¹ * shell M.V t) ?_ (inv_mul_cancel₀ hz.ne')
    (mul_pos (inv_pos.mpr hz) hp) ?_ ?_
  · have l : M.L (Quote.ratio 1 6) (1/6) := by
      simpa using (Quote.Valid.ratio (x := M.delta) (m := 1) (by decide : 0 < 6))
    have h : M.L (Quote.ratio 10 6) (10/6) := by
      simpa using (Quote.Valid.ratio (x := M.delta) (m := 10) (by decide : 0 < 6))
    have a : (6*t)⁻¹*t^6 = 1/6*t^5 := by field_simp
    have c : (6*t)⁻¹*(10*t^3) = 10/6*t^2 := by field_simp
    intro j
    change Fin 4 at j
    fin_cases j
    · change M.L 1 ((6*t)⁻¹*(6*t))
      rw [inv_mul_cancel₀ hz.ne']
      exact M.one
    · change M.L _ ((6*t)⁻¹*t^6)
      rw [a]
      exact l.mul (M.mark.pow 5)
    · change M.L _ ((6*t)⁻¹*(10*t^3))
      rw [c]
      exact h.mul (M.mark.pow 2)
    · change M.L _ ((6*t)⁻¹*(10*t^3))
      rw [c]
      exact h.mul (M.mark.pow 2)
  · rw [mul_inv,inv_inv]
    exact (M.six.mul M.mark).mul (M.inverse 0)
  · change Schedule.shell.price M.V (fun j => (6*t)⁻¹ * u j) ≤ (6*t)⁻¹ * shell M.V t
    rw [Model.scale _ _ _ (inv_pos.mpr hz).le]
    exact le_rfl

private lemma contact (c : ℕ) (g : Kind) (hg : b.kind (c/2) = g) :
    ∃ w p, Usable M (regular b c g) w p := by
  let i := c/2
  let f := g.order (side c)
  let d := index g 0
  let t := M.x i g (f d)
  have ht : 0 < t := M.xp _ _ _
  refine make M (x := fun j => t⁻¹ * M.x i g (f j)) (p := t⁻¹) ?_
    (inv_mul_cancel₀ ht.ne') (inv_pos.mpr ht) ?_ ?_
  · intro j
    split
    next e =>
      subst j
      rw [show t⁻¹ * M.x i g (f d) = 1 from inv_mul_cancel₀ ht.ne']
      exact M.one
    · have e := M.inverse (b.slot i g (f d))
      rw [M.coord_slot i g hg] at e
      rw [mul_comm (t⁻¹)]
      exact (M.point _ _ _).mul e
  · rw [inv_inv]
    exact M.point _ _ _
  · have e := (Kind.contact_order (M.law i g) (side c)).unit
    change g.model.price M.V (fun j => t⁻¹ * (M.x i g ∘ f) j) ≤ t⁻¹
    rw [Model.scale _ _ _ (inv_pos.mpr ht).le,e,mul_one]

lemma choose_ok (k : ℕ) :
    ∃ w p, Usable M (chooseSite b k) w p ∧ (k = 0 → w 1 = M.t) := by
  match k with
  | 0 =>
    obtain ⟨w,p,h,e⟩ := ordinary M
    exact ⟨w,p,h,fun _ => e⟩
  | k+1 =>
    suffices ∃ w p, Usable M (chooseSite b (k+1)) w p by
      obtain ⟨w,p,h⟩ := this
      exact ⟨w,p,h,fun e => (Nat.succ_ne_zero _ e).elim⟩
    match k with
    | 0 =>
      exact marked M
    | 1 =>
      refine make M (x := fun _ => 1) (p := A M.V 1 1 1) (fun _ => M.one)
        rfl (one_pos.trans_le M.lowerU) (M.inverse 2) ?_
      have e : (fun _ : Fin 3 => (1:ℝ)) = ![1,1,1] := by funext i; fin_cases i <;> rfl
      change signed.price M.V (fun _ => 1) ≤ A M.V 1 1 1
      rw [e]
      exact le_rfl
    | c+2 => exact contact M c _ rfl

end Shannon.Complete.Tilt
