module

public import Shannon.FlowerLetters
public import Shannon.FlowerMix

@[expose] public section

/-!
# Contact tables

Each contact is sampled at a strictly positive law on one of the
five alphabets. Four fields suffice for every alphabet. Repeated
frequencies at exchangeable letters share one variable.

The tables are packed little-endian integers. Three bits encode each
alphabet, fifty each mass before normalization, and eighty each
reference in units of 10⁻²⁰. The lower cutoffs give a uniform log
bound even for very small probabilities.
-/

namespace Shannon.Flower.Wide
open Tangent (Price scale)

def word (bits data i : ℕ) := (data >>> (bits*i)) % (2^bits)

structure Book where
  tags : ℕ
  masses : ℕ
  refs : ℕ

/-- Nonempty left fold. -/
def collect {α : Type} (op : α → α → α) : (n : ℕ) → (Fin (n+1) → α) → α
  | 0, f => f 0
  | n+1, f => op (collect op n (f ∘ Fin.castSucc)) (f (Fin.last (n+1)))

lemma collect_sum {α β : Type} [AddCommMonoid β] {op : α → α → α}
    {L : α → β → Prop}
    (hop : ∀ {a b x y}, L a x → L b y → L (op a b) (x+y))
    {n : ℕ} {f : Fin (n+1) → α} {u : Fin (n+1) → β} (h : ∀ i, L (f i) (u i)) :
    L (collect op n f) (∑ i, u i) := by
  induction n with
  | zero => rw [Fin.sum_univ_one]; exact h _
  | succ n ih =>
    rw [collect,Fin.sum_univ_castSucc]
    exact hop (ih (fun i => h (Fin.castSucc i))) (h _)

namespace Book
variable (b : Book)

def kind (i : ℕ) : Kind :=
  match word 3 b.tags i with
  | 0 => .bin
  | 1 => .tri
  | 2 => .corner
  | 3 => .shell
  | _ => .line

def ref (i : ℕ) := max (scale/5000000) (min (word 80 b.refs i) (128*scale))

def field (i j : ℕ) := max 1000000000 (word 50 b.masses (4*i+j))
def mass (i : ℕ) (g : Kind) (j : g.Index) := b.field i j

def total (i : ℕ) (g : Kind) := collect (· + ·) g.last (b.mass i g)

noncomputable def freq (i : ℕ) (g : Kind) (j : g.Index) : ℝ :=
  (b.mass i g j : ℝ) / b.total i g

lemma total_eq (i : ℕ) (g : Kind) : ∑ j, b.mass i g j = b.total i g := by
  exact (collect_sum (L := Eq) (op := Nat.add) (fun h k => congrArg₂ Nat.add h k)
    (f := b.mass i g) (u := b.mass i g) (fun _ => rfl)).symm

lemma total_pos (i : ℕ) (g : Kind) : 0 < b.total i g := by
  rw [← total_eq]
  exact Finset.sum_pos (fun _ _ => Nat.lt_of_lt_of_le (by decide) (le_max_left _ _))
    Finset.univ_nonempty

lemma total_hi (i : ℕ) (g : Kind) : b.total i g ≤ 5000000000000000 := by
  have h (j) : b.field i j ≤ 2^50 :=
    max_le (by decide) (Nat.mod_lt _ (by decide)).le
  rw [← total_eq]
  have hc : (Finset.univ : Finset g.Index).card ≤ 4 := by
    simp only [Finset.card_univ,Fintype.card_fin]
    cases g <;> decide
  calc
    _ ≤ ∑ _j : g.Index, 2^50 := Finset.sum_le_sum (fun _ _ => h _)
    _ ≤ 4 * 2^50 := by rw [Finset.sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hc
    _ ≤ _ := by decide

lemma freq_low (i : ℕ) (g : Kind) (j : g.Index) : 1/5000000 ≤ b.freq i g j := by
  have h : (1000000000:ℝ) ≤ b.mass i g j := by
    exact_mod_cast (le_max_left 1000000000 (word 50 b.masses (4*i+j)))
  have u : (b.total i g:ℝ) ≤ 5000000000000000 := by exact_mod_cast b.total_hi i g
  rw [freq,le_div_iff₀ (by exact_mod_cast b.total_pos i g : (0:ℝ) < b.total i g)]
  linarith only [h,u]

lemma freq_pos (i : ℕ) (g : Kind) (j : g.Index) : 0 < b.freq i g j :=
  lt_of_lt_of_le (by norm_num) (b.freq_low i g j)

lemma sum_freq (i : ℕ) (g : Kind) : ∑ j, b.freq i g j = 1 := by
  simp only [freq,← Finset.sum_div,← Nat.cast_sum,b.total_eq]
  exact div_self (by exact_mod_cast (b.total_pos i g).ne')

def representative (i : ℕ) (g : Kind) (j : g.Index) : g.Index :=
  if b.mass i g (g.turn j) = b.mass i g j ∧ g.turn j < j then g.turn j else j

def slot (i : ℕ) (g : Kind) (j : g.Index) :=
  4*i+(b.representative i g j).val+8

def point (i : ℕ) : Quote := .amount (Price.direct b.ref i)
def inv (i : ℕ) : Quote := .amount (Price.inverse b.ref i)

/-- A mismatched table index provides no estimate. -/
def atPoint (i : ℕ) (g : Kind) (j : g.Index) : Quote :=
  if b.kind i = g then b.point (b.slot i g j) else .idle

def coeff (i : ℕ) (g : Kind) (j : g.Index) : Quote :=
  if b.kind i = g then
    Quote.ratio (b.mass i g j) (b.total i g) * b.inv (b.slot i g j)
  else .idle

end Book
end Shannon.Flower.Wide
