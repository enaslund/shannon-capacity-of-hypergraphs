module

public import Shannon.Extension

/-!
# Changing the weights

We use real arguments for convexity and slopes. Converting to nonnegative
reals at the alphabet boundary extends every price by taking positive
parts coordinatewise.
-/

@[expose] public section
noncomputable section
namespace Shannon

open scoped NNReal

structure Model (α : Type) where
  H : Weak α
  diag : ∀ x, H x x x

variable {α β : Type} [Fintype α] [Fintype β]

def Model.graph (M : Model α) (w : α → ℝ) : Weighted :=
  ⟨α, M.H, M.diag, fun i => (w i).toNNReal⟩

def Model.price (M : Model α) (V : Valuation) (w : α → ℝ) : ℝ :=
  V.val (M.graph w)

/-- A singleton of weight a plays the role of the center.
In B the second letter is the doubled one. -/
def arms (k : ℕ) : Model (Fin (k+1)) := ⟨Ak k, fun _ => .inl ⟨rfl,rfl⟩⟩

namespace Valuation

variable (V : Valuation)

def A (a b c : ℝ) := (arms 2).price V ![a,b,c]
def F (a b : ℝ) := V.A a b b
def B (a b : ℝ) := (arms 1).price V ![a,b]
def three (a b : ℝ) := (arms 3).price V ![a,b,b,b]

/-- Infima of forward secants at the two endpoints. -/
def lam := sInf {r | ∃ t : ℝ, 0 < t ∧ r = (V.B 1 t - 1) / t}
def sig := sInf {r | ∃ t : ℝ, 0 < t ∧ r = (V.F t 1 - 1) / t}

end Valuation

lemma Weighted.bdd (G : Weighted) : BddAbove G.rates := by
  obtain ⟨V⟩ := Tensor.global_exists ⟨Weighted.atom 1, (), zero_lt_one⟩
  exact ⟨V.price G, fun _ => V.rate_le⟩

lemma Weighted.unit_capacity (M : Model α) :
    (M.graph fun _ => 1).capacity = Shannon.capacity M.H := by
  have h : (M.graph fun _ => 1).rates = Shannon.rates M.H := by
    simp [Weighted.rates, Shannon.rates, Model.graph]
  exact congrArg sSup h

namespace Valuation
variable (V : Valuation)

lemma code_bound (G : Weighted) {n : ℕ} (hn : 0 < n) {ι : Type} [Fintype ι]
    (w : ι → Fin n → G.Letter) (hw : IsCode G.H w) :
    ∑ i, ∏ j, (G.mass (w i j) : ℝ) ≤ V.val G ^ n := by
  have h := (le_csSup G.bdd ⟨n, hn, ι, inferInstance, w, hw, rfl⟩).trans (V.dominates G)
  have hp : 0 ≤ ∑ i, ∏ j, (G.mass (w i j) : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  simpa only [Real.rpow_inv_natCast_pow hp hn.ne'] using
    pow_le_pow_left₀ (Real.rpow_nonneg hp _) h n

lemma singleton (G : Weighted) (i : G.Letter) : (G.mass i : ℝ) ≤ V.val G := by
  simpa using V.code_bound G (by decide : 0 < 1) (fun (_ : Unit) _ => i)
    (fun _ _ _ _ => ⟨rfl,rfl⟩)

@[simp] lemma atom (r : ℝ≥0) : V.val (Weighted.atom r) = r := by
  refine le_antisymm ((V.upper _).trans ?_) (V.singleton (Weighted.atom r) ())
  change (∑ _ : Unit, (r : ℝ)) ≤ r
  simp

/-- A map into P pulls every weak triple back to Q. -/
lemma transport {Q P : Weighted} (f : Q.Letter → P.Letter)
    (h : ∀ i j k, P.H (f i) (f j) (f k) → Q.H i j k)
    (w : ∀ i, (Q.mass i : ℝ) ≤ P.mass (f i)) : V.val Q ≤ V.val P := by
  let X (i) := Weighted.atom (P.mass (f i))
  exact V.quotient (B := X)
    ⟨fun i _ => f i, fun i j k _ _ _ => h i j k, fun _ _ _ _ _ => trivial, fun _ _ => rfl⟩
    (fun i => (w i).trans_eq (V.atom _).symm)

end Valuation

namespace Model

variable (M : Model α) (V : Valuation)

lemma nonneg (w : α → ℝ) : 0 ≤ M.price V w := V.nonneg _

lemma lower (w : α → ℝ) (i : α) : w i ≤ M.price V w :=
  (Real.le_coe_toNNReal _).trans (V.singleton (M.graph w) i)

lemma upper {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) : M.price V w ≤ ∑ i, w i := by
  refine (V.upper (M.graph w)).trans ?_
  exact Finset.sum_le_sum fun i _ => (Real.coe_toNNReal _ (hw i)).le

lemma map {N : Model β} {u : α → ℝ} {v : β → ℝ} (f : α → β)
    (h : ∀ x y z, N.H (f x) (f y) (f z) → M.H x y z)
    (hw : ∀ i, u i ≤ v (f i)) : M.price V u ≤ N.price V v :=
  V.transport (Q := M.graph u) (P := N.graph v) f h fun i =>
    NNReal.coe_le_coe.mpr (Real.toNNReal_mono (hw i))

lemma mono {u v : α → ℝ} (h : ∀ i, u i ≤ v i) : M.price V u ≤ M.price V v :=
  M.map V id (fun _ _ _ => id) h

lemma scale (w : α → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    M.price V (fun i => r * w i) = r * M.price V w := by
  let P := M.graph (fun i => r * w i)
  let Q := (Weighted.atom r.toNNReal).prod (M.graph w)
  have hm (i : α) : P.mass i = Q.mass ((), i) := Real.toNNReal_mul hr
  have he : V.val P = V.val Q :=
    (V.transport (Q := P) (P := Q) (fun i => ((),i)) (fun _ _ _ h => h.2)
      (fun i => (congrArg NNReal.toReal (hm i)).le)).antisymm
      (V.transport (Q := Q) (P := P) Prod.snd (fun _ _ _ h => ⟨trivial,h⟩)
        (fun i => (congrArg NNReal.toReal (hm i.2)).ge))
  change V.val P = r * V.val _
  rw [he, V.multiply, V.atom, Real.coe_toNNReal _ hr]

/-- Group corresponding vertices of the disjoint union into independent pairs. -/
lemma combine {w u v : α → ℝ} (h : ∀ i, w i ≤ u i + v i) :
    M.price V w ≤ M.price V u + M.price V v := by
  let P := (M.graph u).sum (M.graph v)
  let B (i : α) := (Weighted.atom (u i).toNNReal).sum (Weighted.atom (v i).toNNReal)
  let D : Projection P (M.graph w) B :=
    { map := fun i => Sum.elim (fun _ => .inl i) (fun _ => .inr i)
      projects := by
        intro i j k x y z
        cases x <;> cases y <;> cases z <;> first | exact id | exact False.elim
      within := by
        intro i x y z
        cases x <;> cases y <;> cases z <;> first | exact fun _ => trivial | exact False.elim
      weights := by intro i x; cases x <;> rfl }
  unfold price
  rw [← V.additive]
  refine V.quotient D fun i => ?_
  change ((w i).toNNReal : ℝ) ≤ V.val (B i)
  rw [V.additive, V.atom, V.atom, Real.coe_toNNReal']
  exact max_le ((h i).trans (add_le_add (Real.le_coe_toNNReal _) (Real.le_coe_toNNReal _)))
    (by positivity)

lemma mix {w u v : α → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ i, w i ≤ a * u i + b * v i) :
    M.price V w ≤ a * M.price V u + b * M.price V v := by
  rw [← M.scale V u ha, ← M.scale V v hb]
  exact M.combine V h

end Model
end Shannon
