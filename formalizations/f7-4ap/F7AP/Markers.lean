module

public import F7AP.Layers

/-!
# A change of alphabet at a mark

The key invariant on two suffix sets X,Y forbids a Y middle between X
endpoints. We can impose it with the other middle arbitrary in the ambient
alphabet. At an ordinary plane this ambient alphabet will be R ∪ L ∪ {0}.
-/

@[expose] public section
noncomputable section
namespace Shannon.Seven
open Space
variable {α β : Type} [Space α] [Space β]

/-- With endpoints in A,D neither middle can belong to B. -/
def Apart (A B D : Set α) : Prop :=
  ∀ ⦃a b c d : α⦄, a ∈ A → d ∈ D → weak a b c d → b ∉ B ∧ c ∉ B

namespace Apart
variable {A B D E : Set α} {X Y Z : Set β}

lemma flip (h : Apart A B D) : Apart D B A :=
  fun _ _ _ _ ha hd e => (h hd ha (rev e)).symm

lemma fst (h : Apart A B D) : Apart (A ×ˢ X) (B ×ˢ Y) (D ×ˢ Z) :=
  fun _ _ _ _ ha hd e => ⟨fun hb => (h ha.1 hd.1 e.1).1 hb.1,
    fun hc => (h ha.1 hd.1 e.1).2 hc.1⟩

lemma snd (h : Apart X Y Z) : Apart (A ×ˢ X) (B ×ˢ Y) (D ×ˢ Z) :=
  fun _ _ _ _ ha hd e => ⟨fun hb => (h ha.2 hd.2 e.2).1 hb.2,
    fun hc => (h ha.2 hd.2 e.2).2 hc.2⟩

lemma middle (h : Apart A B D) (k : Apart A E D) : Apart A (B ∪ E) D :=
  fun _ _ _ _ ha hd e => ⟨fun hb => hb.elim (h ha hd e).1 (k ha hd e).1,
    fun hc => hc.elim (h ha hd e).2 (k ha hd e).2⟩

lemma left (h : Apart A B D) (k : Apart E B D) : Apart (A ∪ E) B D :=
  fun _ _ _ _ ha hd e => ha.elim (fun t => h t hd e) fun t => k t hd e

lemma split (h : Apart A B A) (k : Apart A B D) (l : Apart D B D) : Apart (A ∪ D) B (A ∪ D) :=
  (h.left k.flip).flip.left (k.left l).flip

end Apart

variable {A B R L W : Set α} {x y r w : ℝ}

/-- Give A score one and B score zero. In a mixed progression exactly one
endpoint and neither middle can use A. -/
lemma Price.add (a : Price A x) (b : Price B y) (same : Apart A B A)
    (mix : Apart A A B) (other : Apart B A B) : Price (A ∪ B) (x + y) := by
  let S (i : Bool) := if i then A else B
  let f (i : Bool) := if i then 1 else 0
  have h : Scores S f := by
    intro i j k l u v z t hu hv hz ht e
    cases i <;> cases l
    · obtain ⟨p, q⟩ := other hu ht e
      cases j <;> cases k <;> first | contradiction | decide
    · obtain ⟨p, q⟩ := mix.flip hu ht e
      cases j <;> cases k <;> first | contradiction | decide
    · obtain ⟨p, q⟩ := mix hu ht e
      cases j <;> cases k <;> first | contradiction | decide
    · obtain ⟨p, q⟩ := same hu ht e
      cases j <;> cases k <;> first | contradiction | decide
  have k (i) : Price (S i) (if i then x else y) := by cases i; exact b; exact a
  have sub (i : Bool) : S i ⊆ A ∪ B := by
    cases i
    · exact Set.subset_union_right
    · exact Set.subset_union_left
  simpa [Fintype.sum_bool] using Price.sum sub h k

/-- A row of length s represents the marked words W = Rⁱ Z Lˢ⁻¹⁻ⁱ
and the unmarked words Rˢ. Here R,L already denote the constant blocks
of length s. The marked words receive Y and the unmarked words receive X. -/
structure Row (R L W : Set α) (r w : ℝ) : Prop where
  right : Price R r
  left : Price L r
  same : Apart W L W
  mix : Apart W L R
  run : ∀ {β : Type} [Space β] {X Y : Set β} {x y : ℝ}, Price X x → Price Y y →
    Apart X Y X → Price ((W ×ˢ Y) ∪ (R ×ˢ X)) (w * y + r * x)

namespace Row

lemma start (a : Price R r) (b : Price L r) (z : Price W w) (same : Apart W L W)
    (mix : Apart W L R) (other : Apart W R W) (cross : Apart W W R) : Row R L W r w :=
  ⟨a, b, same, mix, fun h k e => (z.prod k).add (a.prod h) other.fst cross.fst e.snd⟩

/-- Separation for the next row follows by looking either at the mark
or, when both endpoints are unmarked, at the old suffix. -/
lemma extend (h : Row R L W r w) {X Y : Set β} (e : Apart X Y X) :
    Apart ((W ×ˢ Y) ∪ (R ×ˢ X)) (L ×ˢ Y) ((W ×ˢ Y) ∪ (R ×ˢ X)) :=
  h.same.fst.split h.mix.fst e.snd

lemma marked (h : Row R L W r w) : Price W w := by
  have k := h.run (Price.zero (∅ : Set Unit)) (Price.single ()) (fun _ _ _ _ ha => ha.elim)
  simpa using k.map Prod.fst (B := W) (by simp [Set.MapsTo])
    (fun _ _ _ _ p => ⟨p, trivial⟩)

variable {R' L' W' : Set β} {r' w' : ℝ}

/-- Concatenating groups puts the mark either in the first group, followed
by L', or in the second, preceded by R. -/
lemma cat (h : Row R L W r w) (k : Row R' L' W' r' w') :
    Row (R ×ˢ R') (L ×ˢ L') ((W ×ˢ L') ∪ (R ×ˢ W')) (r * r') (w * r' + r * w') := by
  refine ⟨h.right.prod k.right, h.left.prod k.left,
    h.same.fst.split h.mix.fst k.same.snd, h.mix.fst.left k.mix.snd, ?_⟩
  intro γ _ X Y x y a b e
  have p := h.run (k.run a b e) (k.left.prod b) (k.extend e)
  rw [show (w * r' + r * w') * y + r * r'*x = w * (r'*y) + r * (w'*y + r'*x) by ring]
  refine p.map (fun t => ((t.1, t.2.1), t.2.2)) ?_ (fun _ _ _ _ q => ⟨q.1.1, q.1.2, q.2⟩)
  rintro t (⟨u, v, m⟩ | ⟨u, (⟨v, m⟩ | ⟨v, m⟩)⟩)
  · exact .inl ⟨.inl ⟨u, v⟩, m⟩
  · exact .inl ⟨.inr ⟨u, v⟩, m⟩
  · exact .inr ⟨⟨u, v⟩, m⟩

/-- Reading backwards interchanges R and L and visits the second group first. -/
lemma catRev (h : Row L R W r w) (k : Row L' R' W' r' w') :
    Row (L ×ˢ L') (R ×ˢ R') ((W ×ˢ L') ∪ (R ×ˢ W')) (r * r') (w * r' + r * w') := by
  refine ⟨h.right.prod k.right, h.left.prod k.left,
    h.same.fst.split k.mix.flip.snd k.same.snd, h.mix.fst.left k.mix.snd, ?_⟩
  intro γ _ X Y x y a b e
  have p := k.run (h.run a b e) (h.left.prod b) (h.extend e)
  rw [show (w * r' + r * w') * y + r * r'*x = w'*(r * y) + r'*(w * y + r * x) by ring]
  refine p.map (fun t => ((t.2.1, t.1), t.2.2)) ?_ (fun _ _ _ _ q => ⟨q.1.2, q.1.1, q.2⟩)
  rintro t (⟨u, v, m⟩ | ⟨u, (⟨v, m⟩ | ⟨v, m⟩)⟩)
  · exact .inl ⟨.inr ⟨v, u⟩, m⟩
  · exact .inl ⟨.inl ⟨v, u⟩, m⟩
  · exact .inr ⟨⟨v, u⟩, m⟩

end Row
end Shannon.Seven
