module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Five-row relations and weighted codes

The role of each row is fixed across all coordinates. An independent family
has only constant readings, including when some indices are repeated.
-/

@[expose] public section
noncomputable section
namespace Shannon

/-- A relation on five ordered letters. -/
abbrev FiveRel (α : Type) := (Fin 5 → α) → Prop

variable {α ι : Type} {n : ℕ}

/-- Every five words passing the test in each coordinate have equal indices. -/
def IsCode (H : FiveRel α) (w : ι → Fin n → α) : Prop :=
  ∀ i : Fin 5 → ι, (∀ c, H fun t => w (i t) c) → ∀ t u, i t = i u

/-- The nth roots of the sizes of all finite codes of positive length. -/
def rates (H : FiveRel α) : Set ℝ :=
  {r | ∃ n : ℕ, 0 < n ∧ ∃ (ι : Type) (f : Fintype ι) (w : ι → Fin n → α),
    IsCode H w ∧ r = (@Fintype.card ι f : ℝ) ^ (n⁻¹ : ℝ)}

/-- Shannon capacity of a five-row relation. -/
def capacity (H : FiveRel α) : ℝ := sSup (rates H)

/-- Affine lines over the five-element field, including constant readings. -/
def P55 : FiveRel (ZMod 5) :=
  fun y => ∃ x d : ZMod 5, ∀ t, y t = x + t.val * d

/-- Zero-sum readings over the same field. -/
def Z : FiveRel (ZMod 5) := fun y => ∑ t, y t = 0

namespace Lines
open Finset

abbrev Flat (x : Fin 5 → α) : Prop := ∀ t u, x t = x u

theorem flat_iff {x : Fin 5 → α} : Flat x ↔ x = fun _ => x 0 :=
  ⟨fun h => funext fun i => h i 0, fun h i j => (congrFun h i).trans (congrFun h j).symm⟩

/-- Finite alphabets with diagonal readings and nonnegative real weights. -/
structure Box where
  A : Type
  [fin : Fintype A]
  rel : FiveRel A
  diag : ∀ x, rel (fun _ => x)
  wt : A → ℝ
  nn : ∀ x, 0 ≤ wt x

attribute [instance] Box.fin

namespace Box
variable {G H K L : Box}

def Indep (G : Box) (w : ι → G.A) : Prop :=
  ∀ i : Fin 5 → ι, G.rel (fun t => w (i t)) → Flat i

theorem Indep.injective {w : ι → G.A} (h : G.Indep w) : Function.Injective w := by
  intro i j e
  let v (t : Fin 5) := if t = 0 then i else j
  have hv : (fun t => w (v t)) = fun _ => w j := by funext t; unfold v; split <;> simp_all
  have h' := h v (by rw [hv]; exact G.diag _) 0 1
  simpa [v] using h'

/-- A bound on the weight of every one-coordinate independent family. -/
def Fits (G : Box) (r : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (w : ι → G.A), G.Indep w → ∑ i, G.wt (w i) ≤ r

theorem Fits.nonneg {r : ℝ} (h : G.Fits r) : 0 ≤ r := by
  simpa using h Empty Empty.elim (fun i _ t => isEmptyElim (i t))

theorem Fits.mono {r s : ℝ} (h : G.Fits r) (e : r ≤ s) : G.Fits s :=
  fun ι _ w hw => (h ι w hw).trans e

def tensor (G H : Box) : Box where
  A := G.A × H.A
  rel x := G.rel (fun i => (x i).1) ∧ H.rel (fun i => (x i).2)
  diag _ := ⟨G.diag _, H.diag _⟩
  wt x := G.wt x.1 * H.wt x.2
  nn _ := mul_nonneg (G.nn _) (H.nn _)

scoped infixr:70 " ⊗₅ " => Shannon.Lines.Box.tensor

def pi (X : ι → Box) [Fintype ι] [DecidableEq ι] : Box where
  A := ∀ i, (X i).A
  rel x := ∀ i, (X i).rel (fun t => x t i)
  diag _ _ := (X _).diag _
  wt x := ∏ i, (X i).wt (x i)
  nn _ := prod_nonneg fun i _ => (X i).nn _

def power (G : Box) (n : ℕ) : Box := pi fun _ : Fin n => G

def point (r : ℝ) (hr : 0 ≤ r) : Box where
  A := Unit
  rel _ := True
  diag _ := trivial
  wt _ := r
  nn _ := hr

def one := point 1 zero_le_one

/-- A map that pushes independent codes forward and never loses weight. -/
structure Map (G H : Box) where
  f : G.A → H.A
  proj : ∀ x, H.rel (fun t => f (x t)) → G.rel x
  le : ∀ x, G.wt x ≤ H.wt (f x)

namespace Map

def refl (G : Box) : Map G G := ⟨id, fun _ => id, fun _ => le_rfl⟩

def trans (a : Map G H) (b : Map H K) : Map G K :=
  ⟨fun x => b.f (a.f x), fun x h => a.proj x (b.proj _ h),
    fun x => (a.le x).trans (b.le _)⟩

def prod (a : Map G H) (b : Map K L) : Map (G ⊗₅ K) (H ⊗₅ L) :=
  ⟨fun x => (a.f x.1, b.f x.2), fun _ h => ⟨a.proj _ h.1, b.proj _ h.2⟩,
    fun _ => mul_le_mul (a.le _) (b.le _) (K.nn _) (H.nn _)⟩

theorem fits (a : Map G H) {r : ℝ} (h : H.Fits r) : G.Fits r := by
  intro ι _ w hw
  exact (sum_le_sum fun i _ => a.le (w i)).trans
    (h ι (fun i => a.f (w i)) fun i hi => hw i (a.proj _ hi))

def swap (G H : Box) : Map (G ⊗₅ H) (H ⊗₅ G) :=
  ⟨Prod.swap, fun _ h => h.symm, fun _ => (mul_comm _ _).le⟩

def assoc (G H K : Box) : Map ((G ⊗₅ H) ⊗₅ K) (G ⊗₅ H ⊗₅ K) :=
  ⟨fun x => (x.1.1, x.1.2, x.2), fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩,
    fun _ => (mul_assoc _ _ _).le⟩

def braid (G H K L : Box) : Map ((G ⊗₅ H) ⊗₅ K ⊗₅ L) ((G ⊗₅ K) ⊗₅ H ⊗₅ L) :=
  ⟨fun x => ((x.1.1, x.2.1), x.1.2, x.2.2),
    fun _ h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun _ => (mul_mul_mul_comm _ _ _ _).le⟩

def join (G : Box) (n m : ℕ) : Map (G.power n ⊗₅ G.power m) (G.power (n+m)) where
  f x := Fin.append x.1 x.2
  proj x h := by
    change Fin 5 → (Fin n → G.A) × (Fin m → G.A) at x
    change ∀ c, G.rel (fun t => Fin.append (x t).1 (x t).2 c) at h
    exact ⟨fun j => by simpa using h (Fin.castAdd m j), fun j => by simpa using h (Fin.natAdd n j)⟩
  le x := by
    change _ ≤ ∏ i, G.wt (Fin.append x.1 x.2 i)
    rw [Fin.prod_univ_add]
    simp [tensor, power, pi]

def pow (a : Map G H) (n : ℕ) : Map (G.power n) (H.power n) :=
  ⟨fun x j => a.f (x j), fun _ h j => a.proj _ (h j),
    fun x => prod_le_prod₀ (s := univ) (fun j _ => G.nn (x j)) (fun j _ => a.le (x j))⟩

end Map
end Box
end Lines
end Shannon
