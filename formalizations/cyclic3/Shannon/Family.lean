module

public import Shannon.Short
public import Mathlib.Tactic.DeriveFintype

/-!
# The fifteen words and their translates

The first and fourth sites form one pair and the third and second sites
form the other. The six off-diagonal index pairs are in lexicographic order.
-/

@[expose] public section
namespace Shannon.Family

abbrev Digit := Fin 3
abbrev Word := Fin 4 → Digit

/-- The six ordered pairs (i,j) with i ≠ j. -/
def edge : Fin 6 → Digit × Digit := ![(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]

inductive Cell
  | o (i : Digit)
  | x (i : Digit)
  | y (i : Digit)
  | z (e : Fin 6)
  deriving DecidableEq, Fintype

def word : Cell → Word
  | .o i => ![i,-i,i,-i]
  | .x i => ![i-1,-i,i,-i-1]
  | .y i => ![i,-i-1,i-1,-i]
  | .z e => let (i,j) := edge e; ![j,-i,i,-j]

def shift (a : Digit) (c : Cell) : Word := fun l => word c l + a

def family (a : Digit) : Finset Word := Finset.univ.image (shift a)

/-- One representative of each proper triple, including both orders
of the x and y entries when the third entry is z. -/
def proper : Cell → Cell → Cell → Bool
  | .o i, .x j, .x k | .o i, .y j, .y k => i == j && j == k
  | .x i, .z e, .z f => e == f && i == (edge e).1
  | .y j, .z e, .z f => e == f && j == (edge e).2
  | .x i, .y j, .z e | .y j, .x i, .z e => (i,j) == edge e
  | _, _, _ => false

def weak (a b c : Cell) : Bool :=
  (a == b && b == c) || proper a b c || proper b c a || proper c a b

theorem distinct : Function.Injective word := by
  suffices h : ∀ a b, word a = word b → a = b from fun _ _ => h _ _
  decide +kernel

theorem card (a : Digit) : (family a).card = 15 := by
  refine (Finset.card_image_of_injective _ (f := shift a) ?_).trans ?_
  · intro i j h
    exact distinct (funext fun t => add_right_cancel (congrFun h t))
  · rw [Finset.card_univ]; decide +kernel

set_option maxHeartbeats 5000000 in
theorem internal : ∀ i j k, (∀ l, Cyclic3 (word i l) (word j l) (word k l)) ↔
    weak i j k = true := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem separated : ∀ i j k, ¬ ∀ l, Cyclic3 (shift 0 i l) (shift 1 j l) (shift 2 k l) := by
  decide +kernel

theorem no_transversal : ∀ u ∈ family 0, ∀ v ∈ family 1, ∀ w ∈ family 2,
    ¬ ∀ l, Cyclic3 (u l) (v l) (w l) := by
  simpa only [family, Finset.forall_mem_image, Finset.mem_univ, forall_const] using separated

/-- The induced alphabet on the untranslated family. -/
def model : Model Cell where
  H a b c := ∀ l, Cyclic3 (word a l) (word b l) (word c l)
  diag _ _ := .inl ⟨rfl,rfl⟩

def box := (cycleModel.prod cycleModel).prod (cycleModel.prod cycleModel)

def unpack (w : Word) : (Digit × Digit) × Digit × Digit := ((w 0,w 1),w 2,w 3)

lemma columns (x y z : Word) (h : box.H (unpack x) (unpack y) (unpack z)) :
    ∀ i, Cyclic3 (x i) (y i) (z i) := by
  obtain ⟨⟨h₀,h₁⟩,h₂,h₃⟩ := h
  intro i; fin_cases i <;> assumption

lemma invariant : ∀ a b c u : Digit, Cyclic3 (a+u) (b+u) (c+u) → Cyclic3 a b c := by
  decide

private lemma swap : ∀ a b c, Cyclic3 a b c → Cyclic3 b a c := by decide
private lemma rotate : ∀ a b c, Cyclic3 a b c → Cyclic3 b c a := by decide

lemma projection (a b c : Digit) (i j k : Cell)
    (h : ∀ l, Cyclic3 (shift a i l) (shift b j l) (shift c k l)) : repeatModel.H a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    try solve | dsimp [repeatModel]; decide
  · exact (separated i j k h).elim
  · exact (separated i k j (fun l => swap _ _ _ (rotate _ _ _ (rotate _ _ _ (h l))))).elim
  · exact (separated j i k (fun l => swap _ _ _ (h l))).elim
  · exact (separated k i j (fun l => rotate _ _ _ (rotate _ _ _ (h l)))).elim
  · exact (separated j k i (fun l => rotate _ _ _ (h l))).elim
  · exact (separated k j i (fun l => swap _ _ _ (rotate _ _ _ (h l)))).elim

/-- Apply the quotient P, with a full translate at each label. -/
theorem reuse (V : Valuation) : model.unit V * V.p ≤ V.t^4 := by
  let X := model.graph fun _ => 1
  let G := box.graph fun _ => 1
  let Q := repeatModel.graph fun _ => model.unit V
  let R : Projection G Q (fun _ => X) :=
    { map := fun a i => unpack (shift a i)
      projects := fun a b c i j k h => projection a b c i j k (columns _ _ _ h)
      within := fun a i j k h l => invariant _ _ _ a (columns _ _ _ h l)
      weights := fun _ _ => rfl }
  have hp : 0 ≤ model.unit V := V.nonneg X
  have e : V.val Q ≤ box.unit V :=
    V.quotient R (fun _ => (Real.coe_toNNReal _ hp).le)
  have h := repeatModel.scale V (fun _ => 1) hp
  simp only [mul_one] at h
  rw [box, Model.prod_unit, Model.prod_unit] at e
  change repeatModel.price V _ ≤ V.t * V.t * (V.t * V.t) at e
  rw [h] at e
  exact e.trans_eq (by ring)

end Shannon.Family
