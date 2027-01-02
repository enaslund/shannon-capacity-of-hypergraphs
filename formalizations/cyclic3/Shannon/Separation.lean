module

public import Shannon.Blocks

/-!
# Local exclusions for symmetric hosts

For an addition exclude both types of mixed reading. For a binary
gate we need only exclude two occurrences from the zero child with
a single occurrence from the one child.
-/

@[expose] public section
namespace Shannon

variable {α β : Type}

/-- Two adjacent transpositions generate every order of a triple. -/
structure Symmetric3 (W : Weak α) : Prop where
  left : ∀ {x y z}, W x y z → W y x z
  right : ∀ {x y z}, W x y z → W x z y

def Avoid (W : Weak α) (p q r : α → Prop) :=
  ∀ ⦃x y z⦄, p x → q y → r z → W x y z → False

namespace Symmetric3
variable {W : Weak α} {R : Weak β} (h : Symmetric3 W)
include h

lemma rotate {x y z} (e : W x y z) : W y z x := h.right (h.left e)
lemma back {x y z} (e : W x y z) : W z x y := h.left (h.right e)
lemma rev {x y z} (e : W x y z) : W z y x := h.left (h.rotate e)

lemma prod (g : Symmetric3 R) :
    Symmetric3 (fun a b c : α × β => W a.1 b.1 c.1 ∧ R a.2 b.2 c.2) where
  left e := ⟨h.left e.1, g.left e.2⟩
  right e := ⟨h.right e.1, g.right e.2⟩

end Symmetric3

lemma arms_symm (k : ℕ) : Symmetric3 (Ak k) := by
  constructor <;> intro i j l <;> unfold Ak <;> grind

namespace Has

variable {V : Valuation} {D : Host α} {p q r s : α → Prop} {a b c : ℝ}

lemma together (A : Has V D p a) (B : Has V D q b) (sym : Symmetric3 D.H)
    (h : Avoid D.H p p q) (g : Avoid D.H q q p) :
    Has V D (fun x => p x ∨ q x) (a+b) := by
  apply A.add B (fun _ => Or.inl) (fun _ => Or.inr)
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> intro x y z hx hy hz e
  · exact ⟨rfl,rfl⟩
  · exact (h hx hy hz e).elim
  · exact (h hx hz hy (sym.right e)).elim
  · exact (g hy hz hx (sym.rotate e)).elim
  · exact (h hy hz hx (sym.rotate e)).elim
  · exact (g hx hz hy (sym.right e)).elim
  · exact (g hx hy hz e).elim
  · exact ⟨rfl,rfl⟩

lemma binary (A : Has V D p a) (B : Has V D q b) (sym : Symmetric3 D.H)
    (l : ∀ x, p x → s x) (r : ∀ x, q x → s x) (h : Avoid D.H p p q) :
    Has V D s (V.B a b) := by
  apply two (arms 1) A B l r
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> intro x y z hx hy hz e <;>
    try solve | dsimp [arms, Ak]; decide
  · exact (h hx hy hz e).elim
  · exact (h hx hz hy (sym.right e)).elim
  · exact (h hy hz hx (sym.rotate e)).elim

lemma signed (A : Has V D p a) (B : Has V D q b) (C : Has V D r c)
    (sym : Symmetric3 D.H) (h : Avoid D.H p p q) (g : Avoid D.H p p r)
    (e : Avoid D.H p q r) : Has V D (fun _ => True) (V.A a b c) := by
  apply gate (arms 2) (P := ![p,q,r]) _ (fun _ _ _ => trivial)
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> intro x y z hx hy hz d <;>
      try solve | dsimp [arms, Ak]; decide
    · exact (h hx hy hz d).elim
    · exact (g hx hy hz d).elim
    · exact (h hx hz hy (sym.right d)).elim
    · exact (e hx hy hz d).elim
    · exact (g hx hz hy (sym.right d)).elim
    · exact (e hx hz hy (sym.right d)).elim
    · exact (h hy hz hx (sym.rotate d)).elim
    · exact (e hy hx hz (sym.left d)).elim
    · exact (e hz hx hy (sym.back d)).elim
    · exact (g hy hz hx (sym.rotate d)).elim
    · exact (e hy hz hx (sym.rotate d)).elim
    · exact (e hz hy hx (sym.rev d)).elim
  · intro i; fin_cases i <;> assumption

end Has
end Shannon
