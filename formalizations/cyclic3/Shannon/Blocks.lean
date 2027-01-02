module

public import Shannon.Prices
public import Mathlib.Data.Fintype.Sigma

/-!
# Pricing blocks

A host describes the physical coordinates. A proof of `Has V D p a`
exhibits a finite weighted alphabet worth at least a, read inside the
part of D specified by p. Keeping the map, instead of passing to its
image, retains all occurrences of a vertex with different labels.
-/

@[expose] public section
noncomputable section
namespace Shannon
open scoped NNReal

variable {α β ι : Type}

structure Host (α : Type) extends Model α where
  w : α → ℝ

def Weighted.host (G : Weighted) : Host G.Letter :=
  ⟨⟨G.H, G.diag⟩, fun x => G.mass x⟩

def Host.prod (D : Host α) (E : Host β) : Host (α × β) where
  H x y z := D.H x.1 y.1 z.1 ∧ E.H x.2 y.2 z.2
  diag _ := ⟨D.diag _, E.diag _⟩
  w x := D.w x.1 * E.w x.2

structure Inside (D : Host α) (p : α → Prop) (X : Weighted) where
  f : X.Letter → α
  member : ∀ i, p (f i)
  lift : ∀ i j k, D.H (f i) (f j) (f k) → X.H i j k
  wt : ∀ i, D.w (f i) = (X.mass i : ℝ)

def Has (V : Valuation) (D : Host α) (p : α → Prop) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ X, a ≤ V.val X ∧ Nonempty (Inside D p X)

namespace Has

variable {V : Valuation} {D : Host α} {E : Host β} {p q s : α → Prop} {a b : ℝ}

lemma nonneg (h : Has V D p a) : 0 ≤ a := h.1

lemma down (h : Has V D p a) (hb : 0 ≤ b) (e : b ≤ a) : Has V D p b := by
  obtain ⟨_, X, hX, f⟩ := h
  exact ⟨hb, X, e.trans hX, f⟩

lemma weaken (h : Has V D p a) (e : ∀ x, p x → q x) : Has V D q a := by
  obtain ⟨ha, X, hX, ⟨f⟩⟩ := h
  exact ⟨ha, X, hX, ⟨{ f with member := fun i => e _ (f.member i) }⟩⟩

lemma point (x : α) (hp : p x) (ha : 0 ≤ a) (he : D.w x = a) : Has V D p a :=
  ⟨ha, Weighted.atom a.toNNReal, by rw [V.atom, Real.coe_toNNReal _ ha],
    ⟨fun _ => x, fun _ => hp, fun _ _ _ _ => trivial,
      fun _ => he.trans (Real.coe_toNNReal _ ha).symm⟩⟩

lemma full (V : Valuation) (X : Weighted) :
    Has V X.host (fun _ => True) (V.val X) :=
  ⟨V.nonneg _, X, le_rfl, ⟨id, fun _ => trivial, fun _ _ _ => id, fun _ => rfl⟩⟩

lemma embed (h : Has V D p a) {q : β → Prop} (f : α → β)
    (mem : ∀ x, p x → q (f x))
    (rel : ∀ x y z, p x → p y → p z → E.H (f x) (f y) (f z) → D.H x y z)
    (wt : ∀ x, p x → E.w (f x) = D.w x) : Has V E q a := by
  obtain ⟨ha, X, hX, ⟨F⟩⟩ := h
  exact ⟨ha, X, hX, ⟨f ∘ F.f, fun i => mem _ (F.member i), fun i j k e =>
    F.lift _ _ _ (rel _ _ _ (F.member i) (F.member j) (F.member k) e),
    fun i => (wt _ (F.member i)).trans (F.wt i)⟩⟩

lemma scaled (h : Has V D p a) {q : β → Prop} {r : ℝ} (hr : 0 ≤ r)
    (f : α → β) (mem : ∀ x, p x → q (f x))
    (rel : ∀ x y z, p x → p y → p z → E.H (f x) (f y) (f z) → D.H x y z)
    (wt : ∀ x, p x → E.w (f x) = r * D.w x) : Has V E q (r * a) := by
  obtain ⟨ha, X, hX, ⟨F⟩⟩ := h
  refine ⟨mul_nonneg hr ha, (Weighted.atom r.toNNReal).prod X, ?_,
    ⟨fun i => f (F.f i.2), fun i => mem _ (F.member i.2),
      fun i j k e => ⟨trivial, F.lift _ _ _ (rel _ _ _ (F.member i.2) (F.member j.2)
        (F.member k.2) e)⟩, fun i => ?_⟩⟩
  · rw [V.multiply, V.atom, Real.coe_toNNReal _ hr]
    exact mul_le_mul_of_nonneg_left hX hr
  · rw [wt _ (F.member _), F.wt]
    change _ = ((r.toNNReal * X.mass i.2 : ℝ≥0) : ℝ)
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hr]

lemma bound (h : Has V D p a) (G : Weighted) (f : α → G.Letter)
    (rel : ∀ x y z, p x → p y → p z → G.H (f x) (f y) (f z) → D.H x y z)
    (wt : ∀ x, p x → D.w x ≤ G.mass (f x)) : a ≤ V.val G := by
  obtain ⟨_, X, hX, ⟨F⟩⟩ := h
  exact hX.trans (V.transport (f ∘ F.f) (fun i j k e =>
    F.lift _ _ _ (rel _ _ _ (F.member i) (F.member j) (F.member k) e))
    (fun i => (F.wt i).ge.trans (wt _ (F.member i))))

lemma total {G : Weighted} {p : G.Letter → Prop} (h : Has V G.host p a) :
    a ≤ V.val G := h.bound G id (fun _ _ _ _ _ _ => id) fun _ _ => le_rfl

/-- The overlapping quotient rule at an arbitrary internal node. -/
lemma gate [Fintype ι] (M : Model ι) {P : ι → α → Prop} {w : ι → ℝ}
    (A : ∀ i, Has V D (P i) (w i)) (mem : ∀ i x, P i x → p x)
    (test : ∀ i j k x y z, P i x → P j y → P k z → D.H x y z → M.H i j k) :
    Has V D p (M.price V w) := by
  choose B hB using fun i => (A i).2
  let F (i : ι) := (hB i).2.some
  let I := (i : ι) × (B i).Letter
  let f (x : I) := (F x.1).f x.2
  let Z : Weighted :=
    ⟨I, fun x y z => D.H (f x) (f y) (f z), fun _ => D.diag _,
      fun x => (B x.1).mass x.2⟩
  let R : Projection Z (M.graph w) B :=
    { map := fun i x => ⟨i, x⟩
      projects := fun i j k x y z => test i j k _ _ _ ((F i).member x) ((F j).member y)
        ((F k).member z)
      within := fun i x y z => (F i).lift x y z
      weights := fun _ _ => rfl }
  refine ⟨M.nonneg V _, Z, V.quotient R ?_,
    ⟨f, fun x => mem _ _ ((F x.1).member x.2), fun _ _ _ e => e, fun x => (F x.1).wt x.2⟩⟩
  intro i
  change ((w i).toNNReal : ℝ) ≤ _
  rw [Real.coe_toNNReal _ (A i).nonneg]
  exact (hB i).1

/-- An independent family indexed by a finite type, including an empty one. -/
lemma independent [Fintype ι] (f : ι → α) (mem : ∀ i, p (f i)) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (wt : ∀ i, D.w (f i) = w i)
    (test : ∀ i j k, D.H (f i) (f j) (f k) → i = j ∧ j = k) :
    Has V D p (∑ i, w i) := by
  let X : Weighted := ⟨ι, fun i j k => D.H (f i) (f j) (f k), fun _ => D.diag _,
      fun i => (w i).toNNReal⟩
  refine ⟨Finset.sum_nonneg fun i _ => hw i, X, ?_, ⟨f, mem, fun _ _ _ => id,
    fun i => (wt i).trans (Real.coe_toNNReal _ (hw i)).symm⟩⟩
  have hc : IsCode X.H (fun i : ι => fun _ : Fin 1 => i) :=
    fun i j k h => test i j k (h 0)
  have h := V.code_bound X (by decide : 0 < 1) _ hc
  simpa [X, Real.coe_toNNReal _ (hw _)] using h

end Has

/-- A pair of blocks with no mixed readings can be added. -/
def discrete (ι : Type) : Model ι :=
  ⟨fun i j k => i = j ∧ j = k, fun _ => ⟨rfl,rfl⟩⟩

lemma discrete_price [Fintype ι] (V : Valuation) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (discrete ι).price V w = ∑ i, w i := by
  refine ((discrete ι).upper V hw).antisymm ?_
  have hc : IsCode (discrete ι).H (fun i : ι => fun _ : Fin 1 => i) :=
    fun _ _ _ h => h 0
  have h := V.code_bound ((discrete ι).graph w) (by decide : 0 < 1) _ hc
  simpa [Model.price, Model.graph, Real.coe_toNNReal _ (hw _)] using h

namespace Has

variable {V : Valuation} {D : Host α} {p q s : α → Prop} {a b : ℝ}

lemma two (M : Model (Fin 2)) (A : Has V D p a) (B : Has V D q b)
    (l : ∀ x, p x → s x) (r : ∀ x, q x → s x)
    (test : ∀ i j k : Fin 2, ∀ x y z, ![p,q] i x → ![p,q] j y → ![p,q] k z →
      D.H x y z → M.H i j k) :
    Has V D s (M.price V ![a,b]) := by
  refine gate M (P := ![p,q]) ?_ ?_ test
  · intro i; fin_cases i <;> assumption
  · intro i; fin_cases i <;> assumption

lemma add (A : Has V D p a) (B : Has V D q b)
    (l : ∀ x, p x → s x) (r : ∀ x, q x → s x)
    (test : ∀ i j k : Fin 2, ∀ x y z, ![p,q] i x → ![p,q] j y → ![p,q] k z →
      D.H x y z → i = j ∧ j = k) : Has V D s (a + b) := by
  have h := two (discrete _) A B l r test
  rw [discrete_price V _ (by intro i; fin_cases i; exact A.nonneg; exact B.nonneg),
    Fin.sum_univ_two] at h
  exact h

end Has
end Shannon
