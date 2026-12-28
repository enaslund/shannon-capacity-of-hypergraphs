module

public import Shannon.AdmValKCells
public import Shannon.AdmValCost

@[expose] public section

/-!
# Lower bounds for the four-letter valuation

The nested binary tree uses three normalized binary coordinates. After
fixing the first, it can leave either of the other two unrestricted.
-/

namespace Shannon.AdmVal
open Tensor Region Adm Adm.Partition

variable {Ω : Graph} {V : Global Ω}

local instance kOrdered (i j k : Fin 2) : Decidable (S2 i j k) := by unfold S2; infer_instance

/-- Two ways to group the first two corners and use an ordered subgraph. -/
theorem K_lower (V : Global Ω) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    S V d (a+b) ≤ K V a b c d ∧ A V a (S V c b) d ≤ K V a b c d := by
  have hv : Nonneg ![a,b,c,d] := by intro i; fin_cases i <;> assumption
  have cost := Budget.model V evenModel hv
  have pr : Projects (ground evenModel ![a,b,c,d]) evenRel id := fun _ _ _ h => h
  have pt := singleton V evenModel hv
  exact ⟨cost.bound (sun_cover pr (by decide +kernel) (pt 3)
    (plus_cover pr (by decide +kernel) (pt 0) (pt 1))),
    cost.bound (tri_cover pr (by decide +kernel) (pt 0)
      (sun_cover pr (by decide +kernel) (pt 2) (pt 1)) (pt 3))⟩

namespace Expansion

noncomputable section

def bin (a b : ℝ) (i : ℕ) := if i = 0 then b else if i = 1 then a else 1

def mass (v : Fin 4 → ℝ) (w u y x s r : ℝ) (i : ℕ) :=
  v (Fin.ofNat 4 (i/1000)) * (![w,u] (Fin.ofNat 2 (i/100+1)) *
    (bin y x (i/10%10) * bin s r (i%10)))

private lemma rectangle {ι κ : Type} {D : Host ι} {E : Host κ}
    {p : List ι} {q : List κ} {a b : ℝ} (h : Covers V D id p a)
    (g : Covers V E id q b) : Covers V (cross D E) id (List.product p q) (a*b) :=
  cross_can h g (fun _ _ ha hb => List.mem_product.mpr ⟨ha,hb⟩)

private lemma choice {y x : ℝ} (hy : Nonneg ![y,x]) (h : S V y x = 1) (i : ℕ) :
    Covers V (ground Target.ordered ![y,x]) id (choices i) (bin y x i) := by
  unfold choices bin
  split
  · exact singleton V Target.ordered hy 1
  split
  · exact singleton V Target.ordered hy 0
  · exact Can.weaken (whole Target.ordered V hy h).2 (fun j _ => by fin_cases j <;> simp)

private theorem lower {v : Fin 4 → ℝ} {w u y x s r : ℝ} (hv : Nonneg v)
    (hw : Nonneg ![w,u]) (hy : Nonneg ![y,x]) (hs : Nonneg ![s,r])
    (h₀ : S V w u = 1) (h₁ : S V y x = 1) (h₂ : S V s r = 1)
    {t : Tree} (ht : t.check labels rel = true) :
    t.run (exactPrices V) (mass v w u y x s r) ≤ evenModel.price V v := by
  let D := cross (ground evenModel v) (cross (ground Target.ordered ![w,u])
    (cross (ground Target.ordered ![y,x]) (ground Target.ordered ![s,r])))
  have hc := (Budget.model V evenModel hv).pair
    ((Budget.model V Target.ordered hw).pair
      ((Budget.model V Target.ordered hy).pair (Budget.model V Target.ordered hs)))
  change Budget V D (evenModel.price V v * (S V w u * (S V y x * S V s r))) at hc
  rw [h₀,h₁,h₂,mul_one,mul_one,mul_one] at hc
  have hl (i : ℕ) : Covers V D id (labels i) (mass v w u y x s r i) :=
    rectangle (singleton V evenModel hv _) (rectangle (singleton V Target.ordered hw _)
      (rectangle (choice hy h₁ _) (choice hs h₂ _)))
  exact hc.bound (t.sound labels rel (exact_honest V)
    (show Projects D rel id from fun _ _ _ e => e) hl ht)

end
end Expansion

variable {α : Type} (F : Ops α) (gate : ℕ → ℕ)

/-- Gate numbers 0 to 3 price the successive layers from outside in.
Gate number 4 prices the root. Binary arguments are doubled first. -/
def b28 (m n p l w u y x s r : α) :=
  let z₃ := F.sun (gate 3)
    (F.plus (F.mul n (F.mul w s)) (F.mul p u))
    (F.plus (F.mul m (F.mul w y)) (F.mul n (F.mul u s)))
  let z₂ := F.sun (gate 2) z₃
    (F.plus (F.mul n (F.mul w r)) (F.mul m (F.mul u y)))
  let z₁ := F.sun (gate 1) z₂
    (F.plus (F.mul m (F.mul w x)) (F.mul n (F.mul u r)))
  let z₀ := F.sun (gate 0) z₁ (F.mul m (F.mul u x))
  F.sun (gate 4) (F.mul l w) z₀

namespace Sound
open Expansion
variable {F} {L : α → ℝ → Prop} {M N P H W U Y X S' R : α}
  {m n p l w u y x s r : ℝ} (g : Sound V F L)

include g

private lemma nn₂ (hw : L W w) (hu : L U u) : Nonneg ![w,u] := by
  intro i
  fin_cases i
  · exact g.nonneg hw
  · exact g.nonneg hu

private lemma nn₄ (hm : L M m) (hn : L N n) (hp : L P p) (hl : L H l) :
    Nonneg ![m,n,p,l] := by
  intro i
  fin_cases i
  · exact g.nonneg hm
  · exact g.nonneg hn
  · exact g.nonneg hp
  · exact g.nonneg hl

theorem b28 (hm : L M m) (hn : L N n) (hp : L P p) (hl : L H l)
    (hw : L W w) (hu : L U u) (hy : L Y y) (hx : L X x) (hs : L S' s) (hr : L R r)
    (h₀ : S V w u = 1) (h₁ : S V y x = 1) (h₂ : S V s r = 1) :
    ∃ z, z ≤ K V m n p l ∧ L (b28 F gate M N P H W U Y X S' R) z := by
  have z₃ := g.sun (gate 3)
    (g.plus (g.mul hn (g.mul hw hs)) (g.mul hp hu))
    (g.plus (g.mul hm (g.mul hw hy)) (g.mul hn (g.mul hu hs)))
  have z₂ := g.sun (gate 2) z₃
    (g.plus (g.mul hn (g.mul hw hr)) (g.mul hm (g.mul hu hy)))
  have z₁ := g.sun (gate 1) z₂
    (g.plus (g.mul hm (g.mul hw hx)) (g.mul hn (g.mul hu hr)))
  have z₀ := g.sun (gate 0) z₁ (g.mul hm (g.mul hu hx))
  refine ⟨_,?_,g.sun (gate 4) (g.mul hl hw) z₀⟩
  have h := lower (g.nn₄ hm hn hp hl) (g.nn₂ hw hu) (g.nn₂ hy hx) (g.nn₂ hs hr)
    h₀ h₁ h₂ valid
  simp only [dual,Expansion.sun,Expansion.plus,Tree.run,exactPrices,↓reduceIte] at h
  norm_num [mass,bin,Fin.ofNat] at h
  exact h

end Sound
end Shannon.AdmVal
