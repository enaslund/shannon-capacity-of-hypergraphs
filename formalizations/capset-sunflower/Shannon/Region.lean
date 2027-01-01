module

public import Shannon.Target
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# Lower bounds carried by specified subsets of a product

A block is represented by a weighted graph mapping into its host. Every
weak triple must lift along every choice of preimages, so the construction
allows overlap. The host itself need not have a finite alphabet. Only the
graph realizing the bound is required to be finite.
-/

noncomputable section
namespace Shannon.Region

open Tensor
open scoped NNReal

structure Host (α : Type) where
  H : Weak α
  w : α → ℝ

variable {α β ι : Type} {T : Graph} {V : Global T} {D : Host α} {E : Host β}
   {p q : α → Prop} {a b : ℝ}

structure Inside (D : Host α) (p : α → Prop) (X : Graph) where
  f : X.val.Letter → α
  member : ∀ i, p (f i)
  lift : ∀ i j k, D.H (f i) (f j) (f k) → X.val.H i j k
  wt : ∀ i, D.w (f i) = (X.val.mass i : ℝ)

def Has (V : Global T) (D : Host α) (p : α → Prop) (r : ℝ) : Prop :=
  0 < r ∧ ∃ X : Graph, r ≤ V.val X ∧ Nonempty (Inside D p X)

lemma Has.pos (A : Has V D p a) : 0 < a := A.1

lemma point {x : α} (hx : p x) (ha : 0 < a) (he : D.w x = a) : Has V D p a := by
  refine ⟨ha, Binary.atom a ha, (Binary.atom_price V a ha).ge, ⟨fun _ => x, fun _ => hx,
    fun _ _ _ _ => trivial, fun _ => ?_⟩⟩
  exact he.trans (Real.coe_toNNReal _ ha.le).symm

theorem Has.weaken (A : Has V D p a) (h : ∀ x, p x → q x) : Has V D q a := by
  obtain ⟨ha, X, hX, ⟨F⟩⟩ := A
  exact ⟨ha, X, hX, ⟨{ F with member := fun i => h _ (F.member i) }⟩⟩

theorem Has.embed (A : Has V D p a) {q : β → Prop} (f : α → β)
    (mem : ∀ x, p x → q (f x))
    (rel : ∀ x y z, p x → p y → p z → E.H (f x) (f y) (f z) → D.H x y z)
    (wt : ∀ x, p x → E.w (f x) = D.w x) : Has V E q a := by
  obtain ⟨ha, X, hX, ⟨F⟩⟩ := A
  exact ⟨ha, X, hX, ⟨f ∘ F.f, fun i => mem _ (F.member i), fun i j k h =>
    F.lift _ _ _ (rel _ _ _ (F.member i) (F.member j) (F.member k) h),
    fun i => (wt _ (F.member i)).trans (F.wt i)⟩⟩

theorem Has.scaled (A : Has V D p a) {q : β → Prop} {r : ℝ} (hr : 0 < r)
    (f : α → β) (mem : ∀ x, p x → q (f x))
    (rel : ∀ x y z, p x → p y → p z → E.H (f x) (f y) (f z) → D.H x y z)
    (wt : ∀ x, p x → E.w (f x) = r * D.w x) : Has V E q (r * a) := by
  obtain ⟨ha, X, hX, ⟨F⟩⟩ := A
  let Y := Signed.product (Binary.atom r hr) X
  refine ⟨mul_pos hr ha, Y, ?_, ⟨fun i => f (F.f i.2), fun i => mem _ (F.member i.2),
    fun i j k h => ⟨trivial, F.lift _ _ _ (rel _ _ _ (F.member i.2) (F.member j.2)
      (F.member k.2) h)⟩, fun i => ?_⟩⟩
  · rw [V.multiply (Binary.atom r hr) X Y rfl, Binary.atom_price]
    exact mul_le_mul_of_nonneg_left hX hr.le
  · rw [wt _ (F.member _), F.wt]
    change _ = ((r.toNNReal * X.val.mass i.2 : ℝ≥0) : ℝ)
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hr.le]

theorem Has.bound (A : Has V D p a) (G : Graph) (f : α → G.val.Letter)
    (rel : ∀ x y z, p x → p y → p z → G.val.H (f x) (f y) (f z) → D.H x y z)
    (wt : ∀ x, p x → (G.val.mass (f x) : ℝ) = D.w x) : a ≤ V.val G := by
  obtain ⟨_, X, hX, ⟨F⟩⟩ := A
  exact hX.trans (V.transport X G ⟨f ∘ F.f, fun i j k h =>
    F.lift _ _ _ (rel _ _ _ (F.member i) (F.member j) (F.member k) h),
    fun i => NNReal.eq ((wt _ (F.member i)).trans (F.wt i))⟩)

def split (s : Bool) (x y z : Fin 2) : Prop :=
  if s then S2 x y z else x = y ∧ y = z

def gate (V : Global T) (s : Bool) (a b : ℝ) :=
  if s then Binary.S V a b else a + b

theorem pair {s : Bool} {r : α → Prop} (A : Has V D p a) (B : Has V D q b)
    (left : ∀ x, p x → r x) (right : ∀ x, q x → r x)
    (test : ∀ i j k : Fin 2, ∀ x y z : α, ![p, q] i x → ![p, q] j y → ![p, q] k z →
      D.H x y z → split s i j k) :
    Has V D r (gate V s a b) := by
  obtain ⟨ha, X, hX, ⟨F⟩⟩ := A
  obtain ⟨hb, Y, hY, ⟨G⟩⟩ := B
  let Z := Signed.pair s X Y
  refine ⟨?_, Z, ?_, ⟨Sum.elim F.f G.f, ?_, ?_, ?_⟩⟩
  · cases s
    · exact add_pos ha hb
    · change 0 < Binary.S V a b
      rw [Binary.S, dite_eq_left hb]
      exact V.pos _
  · cases s
    · exact (add_le_add hX hY).trans_eq (V.additive X Y Z rfl).symm
    · have he := Binary.value V (a := a) (b := b) hb
        (g := Signed.sun a.toNNReal b.toNNReal (Real.toNNReal_pos.mpr ha)) rfl
      change Binary.S V a b ≤ _
      rw [← he]
      exact V.sun_pair (by rwa [Real.coe_toNNReal _ ha.le]) (by rwa [Real.coe_toNNReal _ hb.le])
  · rintro (i | i)
    · exact left _ (F.member i)
    · exact right _ (G.member i)
  · rintro (i | i) (j | j) (k | k) h
    · exact F.lift i j k h
    · have d := test 0 0 1 _ _ _ (F.member i) (F.member j) (G.member k) h
      cases s
      · simp [split] at d
      · exact rfl
    · have d := test 0 1 0 _ _ _ (F.member i) (G.member j) (F.member k) h
      cases s
      · simp [split] at d
      · exact rfl
    · have d := test 0 1 1 _ _ _ (F.member i) (G.member j) (G.member k) h
      cases s <;> simp [split, S2] at d
    · have d := test 1 0 0 _ _ _ (G.member i) (F.member j) (F.member k) h
      cases s
      · simp [split] at d
      · exact rfl
    · have d := test 1 0 1 _ _ _ (G.member i) (F.member j) (G.member k) h
      cases s <;> simp [split, S2] at d
    · have d := test 1 1 0 _ _ _ (G.member i) (G.member j) (F.member k) h
      cases s <;> simp [split, S2] at d
    · exact G.lift i j k h
  · rintro (i | i)
    · exact F.wt i
    · exact G.wt i

/-- Combine nonempty regions using a quotient on their labels. A region
may occur in more than one branch of the construction. -/
theorem combine {ι α : Type} [Fintype ι] [Nonempty ι] (D : Host α)
    (hd : ∀ x, D.H x x x) (M : Model ι) {P : ι → α → Prop} {w : ι → ℝ}
    {p : α → Prop} (A : ∀ i, Has V D (P i) (w i))
    (mem : ∀ i x, P i x → p x)
    (test : ∀ i j k x y z, P i x → P j y → P k z → D.H x y z → M.H i j k) :
    Has V D p (M.price V w) := by
  choose B hB using fun i => (A i).2
  let F (i : ι) := (hB i).2.some
  let I := (i : ι) × (B i).val.Letter
  let f (x : I) := (F x.1).f x.2
  let j := Classical.arbitrary ι
  obtain ⟨u, hu⟩ := (B j).property
  let Z : Graph :=
    ⟨⟨I, fun x y z => D.H (f x) (f y) (f z), fun _ => hd _,
        fun x => (B x.1).val.mass x.2⟩, ⟨j, u⟩, hu⟩
  have hw : ∃ i, 0 < w i := ⟨j, (A j).pos⟩
  let R : Projection Z.val (M.graph w hw).val (fun i => (B i).val) :=
    { map := fun i x => ⟨i, x⟩
      projects := fun i j k x y z => test i j k _ _ _ ((F i).member x) ((F j).member y)
        ((F k).member z)
      within := fun i x y z => (F i).lift x y z
      weights := fun _ _ => rfl }
  rw [M.eq V hw]
  refine ⟨V.pos _, Z, V.quotient _ _ B R ?_,
    ⟨f, fun x => mem _ _ ((F x.1).member x.2), fun _ _ _ h => h, fun x => (F x.1).wt x.2⟩⟩
  intro i
  change ((w i).toNNReal : ℝ) ≤ _
  rw [Real.coe_toNNReal _ (A i).pos.le]
  exact (hB i).1

end Shannon.Region
