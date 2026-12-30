module

public import Shannon.FlowerSettle

@[expose] public section

/-!
# Normalized input positions

Selectors 0, 1 and 2 denote the ordinary ordered pair, the six-site
shell and the equal-weight signed triple. Higher selectors choose a
contact and its orientation. Divide all weights by the weight of
the blank, and keep a lower estimate of the reciprocal of the cost.
-/

namespace Shannon.Flower.Wide.Product
open Tensor Target Region Adm.Partition Parity

structure Site where
  kind : Kind
  value : Fin 4 → Quote
  refund : Quote

def index (g : Kind) (d : Fin 4) : g.Index := Fin.ofNat g.size (physical g d).val

def site (g : Kind) (v : g.Index → Quote) (r : Quote) : Site :=
  ⟨g,v ∘ index g,r⟩

def regular (b : Book) (c : ℕ) (g : Kind) : Site :=
  let i := c/2
  let f := g.order (side c)
  let l := f (index g 0)
  site g (fun j => if j = index g 0 then 1 else
    b.atPoint i g (f j)*b.inv (b.slot i g l)) (b.atPoint i g l)

def select (b : Book) : ℕ → Site
  | 0 => site .bin (fun _ => 1) (b.inv 3)
  | 1 => site .shell ![1,Quote.ratio 1 6,Quote.ratio 10 6,Quote.ratio 10 6] (6*b.inv 0)
  | 2 => site .tri (fun _ => 1) (b.inv 2)
  | c+3 => regular b c (b.kind (c/2))

variable {b : Book} (M : Panel b)

def Fits (a : Site) (w : Fin 4 → ℝ) (p : ℝ) :=
  w 0 = 1 ∧ (∀ d, M.L (a.value d) (w d)) ∧ 0 < p ∧ M.L a.refund p⁻¹ ∧
  Costs M.V (⟨relation a.kind,w⟩ : Host (Fin 4)) p

private lemma make {g : Kind} {v : g.Index → Quote} {x : g.Index → ℝ}
    {r : Quote} {p : ℝ} (h : ∀ j, M.L (v j) (x j)) (he : x (index g 0) = 1)
    (hp : 0 < p) (hr : M.L r p⁻¹) (hu : g.model.price M.V x ≤ p) :
    ∃ w p, Fits M (site g v r) w p := by
  obtain ⟨X,hX,t⟩ := ground_cost M.V g.model (fun i => (h i).nonneg)
    ⟨index g 0,he.symm ▸ one_pos⟩
  exact ⟨x ∘ index g,p,he,fun _ => h _,hp,hr,
    (show Costs _ _ p from ⟨X,hX.trans hu,t⟩).map (D := ground g.model x)
      (index g) (fun _ _ _ => id) (fun _ => rfl)⟩

private lemma ordinary :
    ∃ w p, Fits M (select b 0) w p ∧ (∀ d, w d = 1) := by
  have e : (fun _ : Fin 2 => (1:ℝ)) = ![1,1] := by funext i; fin_cases i <;> rfl
  have h := ground_cost M.V ordered (w := fun _ => 1) (fun _ => zero_le_one) ⟨0,one_pos⟩
  refine ⟨fun _ => 1,S M.V 1 1,⟨rfl,fun _ => M.one,one_pos.trans_le M.lowerS,
    M.inverse 3,?_⟩,fun _ => rfl⟩
  have u := h.map (E := ⟨relation .bin,fun _ => 1⟩) (index .bin)
    (fun _ _ _ => id) (fun _ => rfl)
  rw [e] at u
  exact u

private lemma contact (c : ℕ) (g : Kind) (hg : b.kind (c/2) = g) :
    ∃ w p, Fits M (regular b c g) w p := by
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

/-- The ordinary pair has both weights equal to one. This also
permits the insertion of whole subfamilies on ordinary positions. -/
lemma select_ok (k : ℕ) :
    ∃ w p, Fits M (select b k) w p ∧ (k = 0 → ∀ d, w d = 1) := by
  match k with
  | 0 =>
    obtain ⟨w,p,h,e⟩ := ordinary M
    exact ⟨w,p,h,fun _ => e⟩
  | k+1 =>
    suffices ∃ w p, Fits M (select b (k+1)) w p by
      obtain ⟨w,p,h⟩ := this
      exact ⟨w,p,h,fun e => (Nat.succ_ne_zero _ e).elim⟩
    match k with
    | 0 =>
      let u : Fin 4 → ℝ := ![6,1,10,10]
      have hp : 0 < (Mask.P M.V) := one_pos.trans_le (Mask.bounds M.V (b := Mask.odd) (by decide)).1
      refine make M (g := .shell) (x := fun j => (6:ℝ)⁻¹*u j) (p := 6⁻¹ * (Mask.P M.V)) ?_
        (inv_mul_cancel₀ (by norm_num : (6:ℝ) ≠ 0)) (by positivity) ?_ ?_
      · intro j
        change Fin 4 at j
        have h (m : ℕ) : M.L (Quote.ratio m 6) (6⁻¹*(m:ℝ)) := by
          rw [mul_comm,← div_eq_mul_inv]
          simpa using Quote.Valid.ratio (x := M.delta) (m := m) (by decide : 0 < 6)
        fin_cases j
        · simpa [u] using M.one
        · simpa [u] using h 1
        · simpa [u] using h 10
        · simpa [u] using h 10
      · rw [mul_inv,inv_inv]
        exact M.six.mul (M.inverse 0)
      · change Schedule.shell.price M.V (fun j => 6⁻¹ * u j) ≤ 6⁻¹ * (Mask.P M.V)
        rw [Model.scale _ _ _ (by norm_num : (0:ℝ) ≤ 6⁻¹)]
        exact mul_le_mul_of_nonneg_left (Mask.p_odd M.V) (by norm_num)
    | 1 =>
      refine make M (x := fun _ => 1) (p := A M.V 1 1 1) (fun _ => M.one)
        rfl (one_pos.trans_le M.lowerU) (M.inverse 2) ?_
      have e : (fun _ : Fin 3 => (1:ℝ)) = ![1,1,1] := by funext i; fin_cases i <;> rfl
      change signed.price M.V (fun _ => 1) ≤ A M.V 1 1 1
      rw [e]
      exact le_rfl
    | c+2 => exact contact M c _ rfl

end Shannon.Flower.Wide.Product
