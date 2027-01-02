module

public import Shannon.Tags

/-!
# Prepending a binary position

The suffix alphabet needs only a distinguished zero mask, a parity
and the fact that a weak reading through zero forces the other masks
to agree. The price of the zero mask is δ. No attached marker belongs
to the subtree in which its remaining suffix is zero.
-/

@[expose] public section
noncomputable section
namespace Shannon.Parity
open Family

structure Masks where
  G : Weighted
  zero : G.Letter
  parity : G.Letter → Bool
  even_zero : parity zero = false
  sym : Symmetric3 G.H
  through : ∀ {x y}, G.H zero x y → x = y

namespace Masks

def start : Masks where
  G := Weighted.atom 1
  zero := ()
  parity _ := false
  even_zero := rfl
  sym := ⟨fun h => h,fun h => h⟩
  through _ := @Subsingleton.elim Unit _ _ _

variable (S : Masks)

abbrev Word := Site × S.G.Letter
def delta : ℝ := S.G.mass S.zero
def board : Host S.Word := ⟨⟨fun x y z => site.H x.1 y.1 z.1 ∧ S.G.H x.2 y.2 z.2,
    fun _ => ⟨site.diag _, S.G.diag _⟩⟩, fun x => S.G.mass x.2⟩

lemma symmetry : Symmetric3 S.board.H := symmetric.prod S.sym

/-- The parity upon entering the subtree is p. An attached marker
belongs to an odd mask with at least one set bit in this subtree. -/
def part (b p : Bool) (x : S.Word) :=
  let r := xor p (S.parity x.2)
  x.1 ∈ (base b r).words ∨ (x.2 ≠ S.zero ∧ r = true ∧ x.1 ∈ (marks b).words)

lemma part_zero {b p : Bool} {x : S.Word} (hx : S.part b p x) (hz : x.2 = S.zero) :
    x.1 ∈ (base b p).words := by
  simpa [part, hz, S.even_zero] using hx

lemma part_layer {b p : Bool} {x : S.Word} (hx : S.part b p x) :
    x.1 ∈ layer b (xor p (S.parity x.2)) := by
  rcases hx with h|⟨_,e,h⟩
  · exact List.mem_append_left _ h
  · rw [layer, e]; exact List.mem_append_right _ h

def root (x : S.Word) := x.2 = S.zero ∧ x.1 ∈ centers.words

lemma root_value (V : Valuation) : Has V S.board S.root (3*S.delta) := by
  rw [mul_comm]
  exact (center_value V).scaled (show 0 ≤ S.delta from by unfold delta; positivity)
    (fun x => (x,S.zero)) (fun _ h => ⟨rfl,h⟩) (fun _ _ _ _ _ _ h => h.1)
    (fun _ _ => (mul_one _).symm)

lemma double_root (b : Bool) : Avoid S.board.H S.root S.root (S.part b false) := by
  rintro x y z ⟨hx,ex⟩ ⟨hy,ey⟩ hz ⟨h,k⟩
  rw [hx,hy] at k
  exact two_centers (b := b) ex ey (S.part_zero hz (S.through k).symm) h

lemma single_root : Avoid S.board.H S.root (S.part false false) (S.part true false) := by
  rintro x y z ⟨hx,ex⟩ hy hz ⟨h,k⟩
  rw [hx] at k
  have e := S.part_layer hy
  rw [S.through k] at e
  exact one_center ex e (S.part_layer hz) h

/-- The labels 0,1 have weights d,e in that order. -/
def prepend (d e : ℝ) : Masks where
  G := ((arms 1).graph ![d,e]).prod S.G
  zero := ((0 : Fin 2),S.zero)
  parity x := xor ((show Fin 2 from x.1) == (1 : Fin 2)) (S.parity x.2)
  even_zero := by simp [S.even_zero]
  sym := (arms_symm 1).prod S.sym
  through {x y} h := by
    have he : ∀ i j : Fin 2, Ak 1 0 i j → i = j := by decide
    exact Prod.ext (he _ _ h.1) (S.through h.2)

variable {d e : ℝ}

lemma delta_next (hd : 0 ≤ d) : (S.prepend d e).delta = d * S.delta := by
  change ((d.toNNReal * S.G.mass S.zero : NNReal) : ℝ) = _
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hd]
  rfl

/-- A physical word after prepending the next bit. -/
abbrev NextWord := Site × Fin 2 × S.G.Letter

def child (b p : Bool) (i : Fin 2) (x : S.NextWord) : Prop :=
  x.2.1 = i ∧ S.part b p (x.1,x.2.2)

def extra (b : Bool) (x : S.NextWord) : Prop :=
  x.2.1 = 1 ∧ x.2.2 = S.zero ∧ x.1 ∈ (marks b).words

variable {S} {V : Valuation} {a : ℝ} {b p : Bool}

lemma child_value (h : Has V S.board (S.part b p) a) (i : Fin 2) (hi : 0 ≤ ![d,e] i) :
    Has V (S.prepend d e).board (S.child b p i) (![d,e] i * a) := by
  apply h.scaled hi (fun x => (x.1,i,x.2)) (fun x g => ⟨rfl,g⟩)
  · exact fun _ _ _ _ _ _ g => ⟨g.1,g.2.2⟩
  · intro x _
    change (((![d,e] i).toNNReal * S.G.mass x.2 : NNReal) : ℝ) = _
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hi]
    rfl

lemma extra_value (V : Valuation) (S : Masks) (b) (he : 0 ≤ e) :
    Has V (S.prepend d e).board (S.extra b) (e*S.delta*3) := by
  have hδ : 0 ≤ S.delta := by unfold delta; positivity
  apply (mark_value V b).scaled (mul_nonneg he hδ) (E := (S.prepend d e).board) (fun x => (x,(1 : Fin 2),S.zero))
    (fun _ h => ⟨rfl,rfl,h⟩) (fun _ _ _ _ _ _ h => h.1)
  intro x _
  change ((e.toNNReal * S.G.mass S.zero : NNReal) : ℝ) = e*S.delta*1
  rw [NNReal.coe_mul, Real.coe_toNNReal _ he, mul_one]
  rfl

lemma left_mem (x : S.NextWord) (h : S.child b p 0 x) :
    (S.prepend d e).part b p x := by
  obtain ⟨a,i,t⟩ := x
  rcases h with ⟨hi,h⟩
  change i = 0 at hi
  subst i
  simp [part, prepend] at h ⊢
  exact h.imp_right fun g => ⟨fun e => g.1 (congrArg Prod.snd e), g.2⟩

lemma right_mem (x : S.NextWord) (h : S.child b (!p) 1 x) :
    (S.prepend d e).part b p x := by
  obtain ⟨a,i,t⟩ := x
  rcases h with ⟨hi,h⟩
  change i = 1 at hi
  subst i
  cases p <;> simp [part, prepend] at h ⊢ <;> grind

lemma extra_mem (x : S.NextWord) (h : S.extra b x) :
    (S.prepend d e).part b false x := by
  obtain ⟨a,i,t⟩ := x
  rcases h with ⟨hi,ht,h⟩
  change i = 1 at hi
  change t = S.zero at ht
  subst i t
  exact Or.inr ⟨fun e => (by decide : (1:Fin 2) ≠ 0) (congrArg Prod.fst e),
    by simp [prepend,S.even_zero], h⟩

lemma zero_zero {p q : Bool} :
    Avoid (S.prepend d e).board.H (S.child b p 0) (S.child b p 0) (S.child b q 1) := by
  rintro x y z ⟨hx,_⟩ ⟨hy,_⟩ ⟨hz,_⟩ ⟨_,w,_⟩
  change Ak 1 x.2.1 y.2.1 z.2.1 at w
  rw [hx,hy,hz] at w
  exact (by decide : ¬ Ak 1 0 0 1) w

lemma zero_extra :
    Avoid (S.prepend d e).board.H (S.child b false 0) (S.child b false 0) (S.extra b) := by
  rintro x y z ⟨hx,_⟩ ⟨hy,_⟩ ⟨hz,_⟩ ⟨_,w,_⟩
  change Ak 1 x.2.1 y.2.1 z.2.1 at w
  rw [hx,hy,hz] at w
  exact (by decide : ¬ Ak 1 0 0 1) w

lemma double_extra (i : Fin 2) :
    Avoid (S.prepend d e).board.H (S.extra b) (S.extra b) (S.child b p i) := by
  rintro x y z ⟨_,hx,u⟩ ⟨_,hy,v⟩ ⟨_,w⟩ ⟨h,_,k⟩
  change S.G.H x.2.2 y.2.2 z.2.2 at k
  rw [hx,hy] at k
  exact two_marks u v (S.part_zero w (S.through k).symm) h

lemma single_extra :
    Avoid (S.prepend d e).board.H (S.extra b) (S.child b false 0) (S.child b true 1) := by
  rintro x y z ⟨_,hx,u⟩ ⟨_,v⟩ ⟨_,w⟩ ⟨h,_,k⟩
  change S.G.H x.2.2 y.2.2 z.2.2 at k
  rw [hx] at k
  have hy : y.1 ∈ layer b (S.parity y.2.2) := by simpa using S.part_layer v
  rw [S.through k] at hy
  exact one_mark u hy (by simpa using S.part_layer w) h

end Masks
end Shannon.Parity
