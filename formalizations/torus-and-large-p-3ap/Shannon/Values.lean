module

public import Shannon.Valuation
public import Shannon.Upper

@[expose] public section

/-!
# Block values in powers of the progression problem
-/

namespace Shannon
open Finset Graph

def Graph.vec (G : Graph) (n : ℕ) : Graph where
  Letter := Fin n → G
  H := power G.H n
  diag _ _ := G.diag _

def cyclic (m : ℕ) [NeZero m] : Graph := ⟨ZMod m, P m, P_diag m⟩

noncomputable def restrict {A : Type} [Finite A] [Add A] (s : Set A) : Graph where
  Letter := s
  finite := Fintype.ofFinite _
  H := induced s
  diag _ := rfl

namespace Valuation

variable (V : Valuation) {G F : Graph}

theorem nonneg (G : Graph) : 0 ≤ V.val G := G.nonneg.trans (V.bounds G).1

theorem one_le (G : Graph) [Nonempty G] : 1 ≤ V.val G :=
  (one_le_capacity G.diag).trans (V.bounds G).1

theorem pos (G : Graph) [Nonempty G] : 0 < V.val G := zero_lt_one.trans_le (V.one_le G)

theorem mono {f : G → F} (h : Reads G F f) : V.val G ≤ V.val F := by
  have b : Blocks F (fun _ : Unit => G) (fun _ => f) (fun _ => 0) :=
    ⟨fun _ => h, fun _ _ _ _ _ _ _ => .inr (.inr ⟨rfl,rfl⟩)⟩
  simpa using V.quotient b

theorem eq {f : G → F} {g : F → G} (hf : Reads G F f) (hg : Reads F G g) :
    V.val G = V.val F := le_antisymm (V.mono hf) (V.mono hg)

theorem ordered (G : Graph) {r : G → ℕ} (h : DirectedOrder G.H r) :
    V.val G = Fintype.card G := by
  apply le_antisymm (V.bounds G).2
  rcases isEmpty_or_nonempty G with e | e
  · simpa using V.nonneg G
  exact (h.full G.diag).trans (V.bounds G).1

theorem vec (G : Graph) (n : ℕ) : V.val (G.vec n) = V.val G ^ n := by
  induction n with
  | zero =>
    have : Nonempty (G.vec 0) := ⟨Fin.elim0⟩
    have hc : Fintype.card (G.vec 0) = 1 := by
      change Fintype.card (Fin 0 → G) = 1
      simp
    rw [pow_zero]
    exact le_antisymm (by simpa [hc] using (V.bounds (G.vec 0)).2) (V.one_le _)
  | succ n h =>
    rw [pow_succ', ← h, ← V.multiply]
    refine V.eq (f := fun x => (x 0, fun i => x i.succ)) (g := fun x => fun j => Fin.cases x.1 x.2 j) ?_ ?_
    · intro x y z e i
      exact Fin.cases e.1 (fun j => e.2 j) i
    · intro x y z e
      exact ⟨e 0, fun i => e i.succ⟩

theorem list (G : Graph) {ι : Type} [Fintype ι] (w : ι → G) (r : ι → ℕ)
    (ho : DirectedOrder (fun i j k => G.H (w i) (w j) (w k)) r) :
    (Fintype.card ι : ℝ) ≤ V.val G := by
  let F : Graph := ⟨ι, fun i j k => G.H (w i) (w j) (w k), fun _ => G.diag _⟩
  exact (V.ordered F ho).ge.trans (V.mono (G := F) (f := w) (fun _ _ _ e => e))

variable {A : Type} [Finite A] [Add A]

noncomputable def Vset (s : Set A) : ℝ := V.val (restrict s)

theorem set_mono {s t : Set A} (h : s ⊆ t) : V.Vset s ≤ V.Vset t :=
  V.mono (G := restrict s) (F := restrict t) (f := fun x => ⟨x.val, h x.property⟩)
    (fun _ _ _ e => e)

theorem set_le_card (s : Set A) : V.Vset s ≤ (s.ncard : ℝ) := by
  have he : s.ncard = Fintype.card (restrict s) := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card (α := (restrict s).Letter)
  rw [he]
  exact (V.bounds _).2

theorem set_empty : V.Vset (∅ : Set A) = 0 := le_antisymm
  (by simpa using V.set_le_card (∅ : Set A)) (V.nonneg _)

theorem set_translate {A : Type} [Finite A] [AddCommGroup A] (s : Set A) (a : A) :
    V.Vset ((a + ·) '' s) = V.Vset s := by
  symm
  let f : s → ((a + ·) '' s : Set A) := fun x => ⟨_,Set.mem_image_of_mem _ x.property⟩
  let g : ((a + ·) '' s : Set A) → s := fun x => ⟨-a + x.val, by
    obtain ⟨x, y, hy, rfl⟩ := x
    simpa using hy⟩
  refine V.eq (G := restrict s) (F := restrict _) (f := f) (g := g) ?_ ?_
  · intro x y z e
    change a + x.val + (a + z.val) = a + y.val + (a + y.val) at e
    rw [add_add_add_comm, add_add_add_comm a y.val] at e
    exact add_left_cancel e
  · intro x y z e
    change -a + x.val + (-a + z.val) = -a + y.val + (-a + y.val) at e
    rw [add_add_add_comm, add_add_add_comm (-a) y.val] at e
    exact add_left_cancel e

end Valuation

/-- The sum of the values, normalized by the ambient number of words. -/
theorem quotient_upper {p d : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
    (V : Valuation) (hT : V.val (cyclic p) = capacity (P p))
    (B : ι → Set (Fin d → ZMod p)) (r : ι → ℕ)
    (h : ∀ i j k, ∀ x ∈ B i, ∀ y ∈ B j, ∀ z ∈ B k, x + z = y + y →
      r i < r j ∨ r k < r j ∨ (i = j ∧ j = k)) :
    (∑ i, V.Vset (B i)) / (p : ℝ) ^ d ≤ (capacity (P p) / p) ^ d ∧
      (capacity (P p) / p) ^ d ≤ J p ^ d := by
  have ho : Blocks ((cyclic p).vec d) (fun i => restrict (B i))
      (fun _ x => x.val) r :=
    ⟨fun _ _ _ _ e => funext e, fun i j k x y z e =>
      h i j k _ x.2 _ y.2 _ z.2 (funext e)⟩
  have hp := one_le_capacity (P_diag p)
  refine ⟨?_, pow_le_pow_left₀ (by positivity) (prime_upper p) d⟩
  rw [div_pow, ← hT, ← V.vec]
  exact div_le_div_of_nonneg_right (V.quotient ho) (by positivity)

end Shannon
