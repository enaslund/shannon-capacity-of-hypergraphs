module

public import F7AP.Basic
public import Mathlib.Data.Fintype.Prod

/-!
# Prices of alphabets

A price is an exponential lower bound with an arbitrarily small loss in
the base. The constant is uniform in the finite set of positions. Using
arbitrary position types lets us fill fibers of a label word directly.
-/

@[expose] public section
noncomputable section
namespace Shannon.Seven
local notation "θ" => capacity4 P74

/-- An alphabet in a fixed number of field coordinates. A progression of
readings must give a weak quadruple of letters. -/
class Space (α : Type) where
  dim : ℕ
  read : α → Fin dim → F
  weak : Weak4 α
  rev : ∀ {a b c d}, weak a b c d → weak d c b a
  pull : ∀ {a b c d}, (∀ i, P74 (read a i) (read b i) (read c i) (read d i)) → weak a b c d

open Space
variable {α β : Type} [Space α] [Space β]

instance : Space F where
  dim := 1
  read x _ := x
  weak := P74
  rev h := ⟨(add_comm _ _).trans h.2, (add_comm _ _).trans h.1⟩
  pull h := h 0

instance : Space Unit where
  dim := 0
  read _ _ := 0
  weak _ _ _ _ := True
  rev _ := trivial
  pull _ := trivial

instance {p : α → Prop} : Space (Subtype p) where
  dim := dim α
  read x := read x.val
  weak a b c d := weak a.val b.val c.val d.val
  rev h := rev h
  pull h := pull h

instance : Space (α × β) where
  dim := dim α + dim β
  read x := Fin.append (read x.1) (read x.2)
  weak a b c d := weak a.1 b.1 c.1 d.1 ∧ weak a.2 b.2 c.2 d.2
  rev h := ⟨rev h.1, rev h.2⟩
  pull h := ⟨pull fun i => by simpa only [Fin.append_left] using h (Fin.castAdd (dim β) i),
    pull fun i => by simpa only [Fin.append_right] using h (Fin.natAdd (dim α) i)⟩

/-- A code in the alphabet A on a set J of positions. -/
structure Code (A : Set α) (J : Type) where
  ι : Type
  [finite : Fintype ι]
  word : ι → J → α
  mem : ∀ i j, word i j ∈ A
  free : ∀ a b c d, (∀ j, weak (word a j) (word b j) (word c j) (word d j)) →
    a = b ∧ b = c ∧ c = d

attribute [instance] Code.finite
variable {A : Set α} {B : Set β} {J : Type} {x y : ℝ}

namespace Code

def size (C : Code A J) : ℝ := Fintype.card C.ι

lemma nonneg (C : Code A J) : 0 ≤ C.size := Nat.cast_nonneg _

def prod (C : Code A J) (D : Code B J) : Code (A ×ˢ B) J where
  ι := C.ι × D.ι
  word x i := (C.word x.1 i, D.word x.2 i)
  mem x i := ⟨C.mem _ _, D.mem _ _⟩
  free a b c d h := by
    obtain ⟨p, q, r⟩ := C.free a.1 b.1 c.1 d.1 fun i => (h i).1
    obtain ⟨u, v, w⟩ := D.free a.2 b.2 c.2 d.2 fun i => (h i).2
    exact ⟨Prod.ext p u, Prod.ext q v, Prod.ext r w⟩

/-- Flatten the array of readings, including the case of zero total length. -/
lemma upper {n : ℕ} (C : Code A (Fin n)) : C.size ≤ (θ ^ dim α) ^ n := by
  let e := finProdFinEquiv (m := dim α) (n := n)
  let w (x : C.ι) (j : Fin (dim α * n)) := read (C.word x (e.symm j).2) (e.symm j).1
  have hw : IsCode4 P74 w := by
    intro a b c d p
    exact C.free _ _ _ _ fun j => pull fun i => by simpa [w] using p (e (i, j))
  rw [← pow_mul]
  by_cases h : dim α * n = 0
  · rw [h, pow_zero, size, Nat.cast_le_one]
    apply Fintype.card_le_one_iff.mpr
    exact fun a b => (hw a b b b fun i => (Nat.not_lt_zero _ (i.isLt.trans_eq h)).elim).1
  exact card_le hw (Nat.pos_of_ne_zero h)

end Code

/-- A price x guarantees codes of size at least c(tx)ⁿ for each 0 < t < 1.
The prefactor c may depend on t but is independent of the length n. -/
structure Price (A : Set α) (x : ℝ) : Prop where
  nonneg : 0 ≤ x
  get : ∀ t : ℝ, 0 < t → t < 1 → ∃ c : ℝ, 0 < c ∧
    ∀ (J : Type) [Fintype J], ∃ C : Code A J, c * (t * x)^(Fintype.card J) ≤ C.size

namespace Price

lemma upper (h : Price A x) : x ≤ θ ^ dim α := by
  have ht : 0 < θ ^ dim α := pow_pos pos _
  by_contra! hx
  obtain ⟨b, hb, hx'⟩ := exists_between hx
  have xp := ht.trans hx
  obtain ⟨c, hc, hC⟩ := h.get (b / x) (div_pos (ht.trans hb) xp) ((div_lt_one xp).mpr hx')
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / c) ((one_lt_div ht).mpr hb)
  obtain ⟨C, hsize⟩ := hC (Fin n)
  rw [Fintype.card_fin, div_mul_cancel₀ _ xp.ne'] at hsize
  rw [div_pow, div_lt_div_iff₀ hc (pow_pos ht _), one_mul, mul_comm _ c] at hn
  exact hn.not_ge (hsize.trans C.upper)

lemma single (a : α) : Price ({a} : Set α) 1 := by
  refine ⟨zero_le_one, fun t ht h => ⟨1, one_pos, fun J _ =>
    ⟨⟨Unit, fun _ _ => a, fun _ _ => rfl, fun _ _ _ _ _ =>
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩, ?_⟩⟩⟩
  simpa [Code.size] using pow_le_one₀ (n := Fintype.card J) ht.le h.le

/-- The empty alphabet also admits price zero. There is one word
when the position set is empty. -/
lemma zero (A : Set α) : Price A 0 := by
  refine ⟨le_rfl, fun _ _ _ => ⟨1, one_pos, fun J _ => ?_⟩⟩
  by_cases h : Nonempty J
  · refine ⟨⟨Empty, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, ?_⟩
    simp [Code.size, Fintype.card_ne_zero]
  · let := not_nonempty_iff.mp h
    exact ⟨⟨Unit, fun _ j => isEmptyElim j, fun _ j => isEmptyElim j,
      fun _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩,
      by simp [Code.size]⟩

lemma field : Price (Set.univ : Set F) θ := by
  refine ⟨pos.le, fun t ht h => ?_⟩
  obtain ⟨c, hc, b⟩ := uniform (mul_pos ht pos) (mul_lt_of_lt_one_left pos h)
  refine ⟨c, hc, fun J _ => ?_⟩
  obtain ⟨ι, f, w, hw, bound⟩ := b (Fintype.card J)
  let e := Fintype.equivFin J
  refine ⟨⟨ι, fun i j => w i (e j), fun _ _ => trivial, ?_⟩, bound⟩
  intro a b c d p
  exact hw _ _ _ _ fun i => by simpa only [e.apply_symm_apply] using! p (e.symm i)

lemma map (h : Price A x) (f : α → β) (mem : Set.MapsTo f A B)
    (pull : ∀ a b c d, weak (f a) (f b) (f c) (f d) → weak a b c d) : Price B x := by
  refine ⟨h.nonneg, fun t ht ht' => ?_⟩
  obtain ⟨c, hc, hC⟩ := h.get t ht ht'
  refine ⟨c, hc, fun J _ => ?_⟩
  obtain ⟨C, b⟩ := hC J
  exact ⟨⟨C.ι, fun i j => f (C.word i j), fun i j => mem (C.mem i j),
    fun _ _ _ _ p => C.free _ _ _ _ fun j => pull _ _ _ _ (p j)⟩, b⟩

lemma prod (h : Price A x) (k : Price B y) : Price (A ×ˢ B) (x * y) := by
  refine ⟨mul_nonneg h.nonneg k.nonneg, fun t ht ht' => ?_⟩
  have h0 := Real.sqrt_pos.2 ht
  have h1 : Real.sqrt t < 1 := by simpa using Real.sqrt_lt_sqrt ht.le ht'
  obtain ⟨c, hc, hC⟩ := h.get _ h0 h1
  obtain ⟨d, hd, hD⟩ := k.get _ h0 h1
  refine ⟨c * d, mul_pos hc hd, fun J _ => ?_⟩
  obtain ⟨C, u⟩ := hC J
  obtain ⟨D, v⟩ := hD J
  refine ⟨C.prod D, ?_⟩
  have p := mul_le_mul u v (mul_nonneg hd.le (pow_nonneg (mul_nonneg h0.le k.nonneg) _)) C.nonneg
  rw [mul_mul_mul_comm, ← mul_pow, mul_mul_mul_comm, Real.mul_self_sqrt ht.le] at p
  change _ ≤ (Fintype.card (C.ι × D.ι) : ℝ)
  rwa [Fintype.card_prod, Nat.cast_mul]

end Price
end Shannon.Seven
