module

public import Shannon.AdmSupport
public import Shannon.Region

@[expose] public section

/-!
# A tree of quotients in a signed cube

A leaf specifies a word of length three. At an internal node the three
choices of leaves, with repetition allowed, must send every weak triple
of words to a weak triple of branches. Overlap is permitted.
-/

namespace Shannon.Adm.Cube

open Tensor Region

abbrev Word := Fin 3 × Fin 3 × Fin 3

def rel (x y z : Word) : Prop :=
  Ak 2 x.1 y.1 z.1 ∧ Ak 2 x.2.1 y.2.1 z.2.1 ∧ Ak 2 x.2.2 y.2.2 z.2.2

def host (w : Word → ℝ) : Host Word := ⟨rel,w⟩

inductive Tree where
  | leaf (x : Word)
  | pair (s : Bool) (i : ℕ) (a b : Tree)
  | node (i : ℕ) (a b c : Tree)

namespace Tree

def words : Tree → List Word
  | leaf x => [x]
  | pair _ _ a b => a.words ++ b.words
  | node _ a b c => a.words ++ b.words ++ c.words

def test₂ (s : Bool) (a b : Tree) : Prop :=
  ∀ i j k : Fin 2, ∀ x ∈ ![a.words,b.words] i, ∀ y ∈ ![a.words,b.words] j,
    ∀ z ∈ ![a.words,b.words] k, rel x y z → split s i j k

def test₃ (a b c : Tree) : Prop :=
  ∀ i j k : Fin 3, ∀ x ∈ ![a.words,b.words,c.words] i, ∀ y ∈ ![a.words,b.words,c.words] j,
    ∀ z ∈ ![a.words,b.words,c.words] k, rel x y z → Ak 2 i j k

local instance (x y z : Fin 3) : Decidable (Ak 2 x y z) := by unfold Ak; infer_instance
local instance (x y z : Word) : Decidable (rel x y z) := by unfold rel; infer_instance

instance (s : Bool) (a b : Tree) : Decidable (test₂ s a b) := by
  unfold test₂ Region.split S2
  infer_instance

instance (a b c : Tree) : Decidable (test₃ a b c) := by
  unfold test₃
  infer_instance

def valid : Tree → Bool
  | leaf _ => true
  | pair s _ a b => a.valid && b.valid && decide (test₂ s a b)
  | node _ a b c => a.valid && b.valid && c.valid && decide (test₃ a b c)

noncomputable def price (V : Global adm) (w : Word → ℝ) : Tree → ℝ
  | leaf x => w x
  | pair s _ a b => gate V s (a.price V w) (b.price V w)
  | node _ a b c => A V (a.price V w) (b.price V w) (c.price V w)

def HasPrice (V : Global adm) (w : Word → ℝ) (t : Tree) :=
  Region.Has V (host w) (fun x => x ∈ t.words) (t.price V w)

variable {V : Global adm} {w : Word → ℝ} {a b c : Tree}

lemma join₂ (s : Bool) (n : ℕ) (ha : HasPrice V w a) (hb : HasPrice V w b)
    (h : test₂ s a b) : HasPrice V w (pair s n a b) := by
  unfold HasPrice at *
  rw [price]
  refine Region.pair ha hb (fun x hx => List.mem_append_left _ hx)
    (fun x hx => List.mem_append_right _ hx) ?_
  intro i j k x y z hx hy hz
  refine h i j k x ?_ y ?_ z ?_
  · fin_cases i <;> exact hx
  · fin_cases j <;> exact hy
  · fin_cases k <;> exact hz

set_option maxHeartbeats 1200000 in
lemma join₃ (n : ℕ) (ha : HasPrice V w a) (hb : HasPrice V w b) (hc : HasPrice V w c)
    (test : test₃ a b c) : HasPrice V w (node n a b c) := by
  obtain ⟨h₁,X,hX,⟨F⟩⟩ := ha
  obtain ⟨h₂,Y,hY,⟨G⟩⟩ := hb
  obtain ⟨h₃,Z,hZ,⟨H⟩⟩ := hc
  unfold HasPrice
  rw [price]
  refine ⟨?_,Signed.triple X Y Z,?_,⟨Sum.elim F.f (Sum.elim G.f H.f),?_,?_,?_⟩⟩
  · exact lt_of_lt_of_le h₁ (Target.signed.lower V ![a.price V w,b.price V w,c.price V w] 0)
  · rw [A_eq V h₁]
    apply V.signed_triple
    · rwa [Real.coe_toNNReal _ h₁.le]
    · rwa [Real.coe_toNNReal _ h₂.le]
    · rwa [Real.coe_toNNReal _ h₃.le]
  · rintro (i|i|i)
    · exact List.mem_append_left _ (List.mem_append_left _ (F.member i))
    · exact List.mem_append_left _ (List.mem_append_right _ (G.member i))
    · exact List.mem_append_right _ (H.member i)
  · rintro (i|i|i) (j|j|j) (k|k|k) h
    · exact F.lift i j k h
    · have bad := test 0 0 1 _ (F.member i) _ (F.member j) _ (G.member k) h
      simp [Ak] at bad
    · have bad := test 0 0 2 _ (F.member i) _ (F.member j) _ (H.member k) h
      simp [Ak] at bad
    · have bad := test 0 1 0 _ (F.member i) _ (G.member j) _ (F.member k) h
      simp [Ak] at bad
    · exact trivial
    · have bad := test 0 1 2 _ (F.member i) _ (G.member j) _ (H.member k) h
      simp [Ak] at bad
    · have bad := test 0 2 0 _ (F.member i) _ (H.member j) _ (F.member k) h
      simp [Ak] at bad
    · have bad := test 0 2 1 _ (F.member i) _ (H.member j) _ (G.member k) h
      simp [Ak] at bad
    · exact trivial
    · have bad := test 1 0 0 _ (G.member i) _ (F.member j) _ (F.member k) h
      simp [Ak] at bad
    · exact trivial
    · have bad := test 1 0 2 _ (G.member i) _ (F.member j) _ (H.member k) h
      simp [Ak] at bad
    · exact trivial
    · exact G.lift i j k h
    · exact trivial
    · have bad := test 1 2 0 _ (G.member i) _ (H.member j) _ (F.member k) h
      simp [Ak] at bad
    · exact trivial
    · exact trivial
    · have bad := test 2 0 0 _ (H.member i) _ (F.member j) _ (F.member k) h
      simp [Ak] at bad
    · have bad := test 2 0 1 _ (H.member i) _ (F.member j) _ (G.member k) h
      simp [Ak] at bad
    · exact trivial
    · have bad := test 2 1 0 _ (H.member i) _ (G.member j) _ (F.member k) h
      simp [Ak] at bad
    · exact trivial
    · exact trivial
    · exact trivial
    · exact trivial
    · exact H.lift i j k h
  · rintro (i|i|i)
    · exact F.wt i
    · exact G.wt i
    · exact H.wt i

lemma inside (V : Global adm) (hw : ∀ x, 0 < w x) (t : Tree) (ht : t.valid = true) :
    HasPrice V w t := by
  induction t with
  | leaf x =>
    unfold HasPrice
    rw [price]
    exact Region.point (by simp [words]) (hw x) rfl
  | pair s n a b ha hb =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact join₂ s n (ha ht.1.1) (hb ht.1.2) ht.2
  | node n a b c ha hb hc =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ht
    exact join₃ n (ha ht.1.1.1) (hb ht.1.1.2) (hc ht.1.2) ht.2

end Tree
end Shannon.Adm.Cube
