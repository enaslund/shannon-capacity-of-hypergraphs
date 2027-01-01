module

public import Shannon.Region
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# Quotients with vanishing weights

We use graphs on positive letters to realize bounds for parts of a product.
The valuation is unchanged on deleting zero letters. This permits a subtree
to omit an entire branch, for instance at a contact on a face.
-/

noncomputable section
namespace Shannon.Tensor.Model
open scoped NNReal

variable {ι : Type} [Fintype ι] {T : Graph} (M : Model ι) (V : Global T)

/-- A reading on the positive letters suffices. -/
theorem of_active {w : ι → ℝ} (G : Graph)
    (f : {i // 0 < w i} → G.val.Letter)
    (rel : ∀ i j k, G.val.H (f i) (f j) (f k) → M.H i.val j.val k.val)
    (wt : ∀ i, G.val.mass (f i) = (w i).toNNReal) :
    M.price V w ≤ V.val G := by
  classical
  by_cases ha : ∃ i, 0 < w i
  · obtain ⟨i₀, hi⟩ := ha
    have : Nonempty ι := ⟨i₀⟩
    apply le_of_forall_pos_le_add
    intro ε he
    have hcard : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let δ := ε / Fintype.card ι
    have hd : 0 < δ := div_pos he hcard
    let u (i : ι) := if 0 < w i then w i else δ
    have hu (i : ι) : 0 < u i := by unfold u; split <;> assumption
    let g (i : ι) : G.val.Letter ⊕ ι :=
      if h : 0 < w i then Sum.inl (f ⟨i, h⟩) else Sum.inr i
    let B := M.graph (fun _ => δ) ⟨i₀, hd⟩
    let P := M.graph u ⟨i₀, hu i₀⟩
    have hr : Weighted.Reading P.val (Binary.union G B).val := by
      refine ⟨g, ?_, ?_⟩
      · change ∀ i j k : ι, _
        intro i j k
        by_cases a : 0 < w i <;> by_cases b : 0 < w j <;> by_cases c : 0 < w k <;>
          simp [P, B, g, a, b, c, Binary.union, Weighted.pair, graph]
        exact rel _ _ _
      · change ∀ i : ι, _
        intro i
        by_cases a : 0 < w i <;>
          simp [g, u, P, B, a, Binary.union, Weighted.pair, graph, wt]
    refine (M.mono V (fun i => (hu i).le) (w := w) (fun i => ?_)).trans ?_
    · unfold u
      split
      · exact le_rfl
      · linarith
    rw [M.eq V ⟨i₀, hu i₀⟩]
    refine (V.transport _ _ hr).trans ?_
    rw [Binary.union_price]
    apply add_le_add le_rfl
    change V.val (M.graph _ _) ≤ _
    rw [← M.eq]
    apply (M.upper V (fun _ => hd.le)).trans
    simp [δ, mul_div_cancel₀ _ hcard.ne']
  · rw [price, dite_eq_right ha]
    exact (V.pos _).le

end Shannon.Tensor.Model

namespace Shannon.Region
open Tensor
open scoped NNReal

variable {α β γ ι : Type} {T : Graph} {V : Global T} {D : Host α} {E : Host β}
    {F : Host γ} {p q : α → Prop} {a b : ℝ}

def Can (V : Global T) (D : Host α) (p : α → Prop) (a : ℝ) : Prop :=
  a = 0 ∨ Has V D p a

namespace Can

lemma nonneg (h : Can V D p a) : 0 ≤ a :=
  h.elim (fun e => e.ge) (fun g => g.pos.le)

lemma zero : Can V D p 0 := Or.inl rfl

lemma weaken (h : Can V D p a) (e : ∀ x, p x → q x) : Can V D q a :=
  h.imp_right (·.weaken e)

lemma le (h : Can V D p a) (hb : 0 ≤ b) (he : b ≤ a) : Can V D p b := by
  rcases hb.eq_or_lt with e|e
  · exact Or.inl e.symm
  rcases h with rfl|⟨_, G, hG, H⟩
  · exact (e.not_ge he).elim
  exact Or.inr ⟨e, G, he.trans hG, H⟩

lemma point {x : α} (hx : p x) (ha : 0 ≤ a) (he : D.w x = a) : Can V D p a := by
  rcases ha.eq_or_lt with e|e
  · exact Or.inl e.symm
  exact Or.inr (Region.point hx e he)

lemma bound (A : Can V D p a) (G : Graph) (f : α → G.val.Letter)
    (rel : ∀ x y z, p x → p y → p z → G.val.H (f x) (f y) (f z) → D.H x y z)
    (wt : ∀ x, p x → (G.val.mass (f x) : ℝ) = D.w x) : a ≤ V.val G :=
  A.elim (fun e => e.le.trans (V.pos _).le) (fun h => h.bound G f rel wt)

lemma mul {q : β → Prop} {r : γ → Prop} (A : Can V D p a) (B : Can V E q b)
    (f : α → β → γ)
    (mem : ∀ x y, p x → q y → r (f x y))
    (rel : ∀ x y z i j k, p x → p y → p z → q i → q j → q k →
      F.H (f x i) (f y j) (f z k) → D.H x y z ∧ E.H i j k)
    (wt : ∀ x i, p x → q i → F.w (f x i) = D.w x * E.w i) :
    Can V F r (a * b) := by
  rcases A with h|⟨ha, X, hX, ⟨U⟩⟩
  · exact Or.inl (by rw [h, zero_mul])
  rcases B with h|⟨hb, Y, hY, ⟨W⟩⟩
  · exact Or.inl (by rw [h, mul_zero])
  let G := Signed.product X Y
  refine Or.inr ⟨mul_pos ha hb, G, ?_, ⟨fun i => f (U.f i.1) (W.f i.2),
    fun _ => mem _ _ (U.member _) (W.member _), ?_, ?_⟩⟩
  · rw [V.multiply X Y G rfl]
    exact mul_le_mul hX hY hb.le (V.pos _).le
  · intro i j k h
    have t := rel _ _ _ _ _ _ (U.member _) (U.member _) (U.member _)
      (W.member _) (W.member _) (W.member _) h
    exact ⟨U.lift _ _ _ t.1, W.lift _ _ _ t.2⟩
  · intro i
    rw [wt _ _ (U.member _) (W.member _), U.wt, W.wt]
    exact (NNReal.coe_mul ..).symm

/-- An internal gate may have arbitrary arity and overlapping child regions.
The projection test is required for every reading of a weak triple. -/
theorem gate [Fintype ι] (M : Model ι) {P : ι → α → Prop} {w : ι → ℝ}
    (A : ∀ i, Can V D (P i) (w i))
    (mem : ∀ i x, P i x → p x)
    (test : ∀ i j k x y z, P i x → P j y → P k z → D.H x y z → M.H i j k) :
    Can V D p (M.price V w) := by
  classical
  by_cases hw : ∃ i, 0 < w i
  · obtain ⟨i₀, h₀⟩ := hw
    let I := {i // 0 < w i}
    let j₀ : I := ⟨i₀, h₀⟩
    have h (i : I) : Has V D (P i.val) (w i.val) :=
      (A i.val).resolve_left i.property.ne'
    choose B hB using fun i => (h i).2
    let T (i : I) := (hB i).2.some
    let J := Σ i : I, (B i).val.Letter
    let f (x : J) := (T x.1).f x.2
    let R (x y z : J) := D.H (f x) (f y) (f z) ∨ x = y ∧ y = z
    let G : Graph := ⟨⟨J, R, fun _ => Or.inr ⟨rfl, rfl⟩, fun x => (B x.1).val.mass x.2⟩, by
      obtain ⟨x, hx⟩ := (B j₀).property
      exact ⟨⟨j₀, x⟩, hx⟩⟩
    let Q : Model I := ⟨fun i j k => M.H i.val j.val k.val, fun _ => M.diag _⟩
    let U := Q.graph (fun i => w i.val) ⟨j₀, h₀⟩
    have hQU := M.of_active V (w := w) U id (fun _ _ _ e => e) (fun _ => rfl)
    have hUG : V.val U ≤ V.val G := by
      refine V.quotient G U B ⟨fun i x => ⟨i, x⟩, ?_, ?_, fun _ _ => rfl⟩ ?_
      · intro i j k x y z g
        rcases g with g|⟨e, h⟩
        · exact test _ _ _ _ _ _ ((T i).member x) ((T j).member y) ((T k).member z) g
        · obtain rfl := congrArg Sigma.fst e
          obtain rfl := congrArg Sigma.fst h
          exact M.diag _
      · intro i x y z g
        rcases g with g|⟨e, h⟩
        · exact (T i).lift x y z g
        · obtain rfl := sigma_mk_injective e
          obtain rfl := sigma_mk_injective h
          exact (B i).val.diag _
      · change ∀ i : I, ((w i.val).toNNReal : ℝ) ≤ _
        intro i
        rw [Real.coe_toNNReal _ i.property.le]
        exact (hB i).1
    exact Or.inr ⟨h₀.trans_le (M.lower V w i₀), G, hQU.trans hUG,
      ⟨f, fun x => mem _ _ ((T x.1).member x.2), fun _ _ _ => Or.inl,
        fun x => (T x.1).wt x.2⟩⟩
  · exact Or.inl (by rw [Model.price, dite_eq_right hw])

end Can
end Shannon.Region
end

/-!
## The four cells of even parity

The weak relation of the auxiliary graph is induced on 10, 01, 11, 22.
The corresponding four-variable price `K` occurs at several gates.
-/

namespace Shannon.Flower.Corners

open Tensor Region

abbrev Sign := Fin 3
abbrev Corner := Fin 4

def cell : Corner → Sign × Sign := ![(1, 0), (0, 1), (1, 1), (2, 2)]
def evenRel (i j k : Corner) : Prop :=
  Ak 2 (cell i).1 (cell j).1 (cell k).1 ∧ Ak 2 (cell i).2 (cell j).2 (cell k).2

instance (i j k : Corner) : Decidable (evenRel i j k) := by
  unfold evenRel Ak
  infer_instance

def evenModel : Model Corner := ⟨evenRel, fun _ => ⟨Ak_diag 2 _, Ak_diag 2 _⟩⟩

noncomputable section
variable {Ω : Graph}

def K (V : Global Ω) (a b c d : ℝ) := evenModel.price V ![a, b, c, d]

end
end Shannon.Flower.Corners
