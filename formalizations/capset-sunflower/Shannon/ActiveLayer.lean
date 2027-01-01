module

public import Shannon.ActiveReduction
public import Shannon.Layer
public import Shannon.Contacts

@[expose] public section

/-!
# The rank bound for a single exceptional letter

We represent a word by the coordinate space of its ones together with
its extension at the exceptional coordinate. Equal-rank proper triples
give cycles. Appending common ones puts every word above the dimension
at which the numerical calculation ends.
-/

noncomputable section
namespace Shannon.Layer
open Tensor Target Flags
variable {T : Graph}
open scoped Classical BigOperators

namespace Active
variable {ι β : Type} [Fintype ι] [DecidableEq ι]
  {V : Global T} {η v : ℝ} {b : ℕ}

def spaces (x : Word ι) (i : ι) : Flag (ι → F) :=
  (coordinate (ones x), adjoin (coordinate (ones x)) (axis i))

lemma dims {x : Word ι} {i : ι} {r : ℕ}
    (hx : ∀ t, x t = 2 ↔ t = i) (hr : (ones x).card = r) : Dims r (spaces x i) := by
  refine ⟨le_sup_left, (coordinate_rank _).trans hr, ?_⟩
  have absent : i ∉ ones x := by simp [ones, (hx i).mpr rfl]
  change Module.finrank F (adjoin (coordinate (ones x)) (axis i)) = _
  rw [adjoin_axis, coordinate_rank, Finset.card_insert_of_notMem absent, hr]

lemma edge {x y z : Word ι} {i j l : ι}
    (hx : ∀ t, x t = 2 ↔ t = i) (hy : ∀ t, y t = 2 ↔ t = j)
    (hz : ∀ t, z t = 2 ↔ t = l) (line : ∀ t, C3 (x t) (y t) (z t))
    (hne : x ≠ y) (rx : (ones x).card = (ones y).card) (ry : (ones y).card = (ones z).card) :
    Edge (spaces x i) (spaces y j) (spaces z l) ∨ Edge (spaces x i) (spaces z l) (spaces y j) := by
  have uniq : ∀ a b c : Fin 3, C3 a b c →
      ((a = 2 ∧ b = 2) ∨ (b = 2 ∧ c = 2) ∨ (c = 2 ∧ a = 2)) →
      a = 2 ∧ b = 2 ∧ c = 2 := by unfold C3; decide
  have sep : ¬ (i = j ∨ j = l ∨ l = i) := by
    intro h
    obtain ⟨p, hp⟩ : ∃ p, x p = 2 ∧ y p = 2 ∧ z p = 2 := by
      rcases h with h | h | h
      · exact ⟨i, uniq _ _ _ (line i) (.inl ⟨(hx _).mpr rfl, (hy _).mpr h⟩)⟩
      · exact ⟨j, uniq _ _ _ (line j) (.inr (.inl ⟨(hy _).mpr rfl, (hz _).mpr h⟩))⟩
      · exact ⟨l, uniq _ _ _ (line l) (.inr (.inr ⟨(hz _).mpr rfl, (hx _).mpr h⟩))⟩
    have he : ∀ a b c : Fin 3, C3 a b c → a ≠ 2 → b ≠ 2 → c ≠ 2 → a = b := by
      unfold C3
      decide
    apply hne
    funext q
    by_cases e : q = p
    · rw [e, hp.1, hp.2.1]
    exact he _ _ _ (line q) ((hx q).not.mpr (by rwa [← (hx p).mp hp.1]))
      ((hy q).not.mpr (by rwa [← (hy p).mp hp.2.1]))
      ((hz q).not.mpr (by rwa [← (hz p).mp hp.2.2]))
  obtain ⟨hij, hjl, hli⟩ := (show i ≠ j ∧ j ≠ l ∧ l ≠ i by tauto)
  obtain ⟨T, _, _, _, h⟩ := equal_rank hx hy hz hij hjl hli line rx ry
  rcases h with ⟨ex, ey, ez⟩ | ⟨ex, ey, ez⟩
  · refine .inr (.inr ⟨coordinate T, axis j, axis i, axis l, ?_, ?_, ?_⟩)
    all_goals simp only [spaces, pair, ex, ey, ez, adjoin_axis]
  · refine .inl (.inr ⟨coordinate T, axis l, axis i, axis j, ?_, ?_, ?_⟩)
    all_goals simp only [spaces, pair, ex, ey, ez, adjoin_axis]

private theorem padded [Fintype β] {r : ℕ} (h : Bound (ι → F) V r η)
    (G : Model β) (w : β → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : β → Word ι) (a : β → ι)
    (inj : Function.Injective x) (pos : ∀ b i, x b i = 2 ↔ i = a b)
    (hr : ∀ b, (ones (x b)).card = r)
    (line : ∀ i j k, G.H i j k → ∀ t, C3 (x i t) (x j t) (x k t)) :
    η * (∑ i, w i) ≤ G.price V w := by
  rw [← cost_univ V G w]
  apply Valued.unrestricted h (L := fun i => spaces (x i) (a i)) _ hw
  refine ⟨fun i _ => dims (pos i) (hr i), ?_⟩
  intro i j k _ _ _ e
  by_cases he : x i = x j
  · refine .inl ⟨inj he, inj (funext fun t => ?_)⟩
    have h' := line i j k e t
    rw [he] at h'
    exact (show ∀ a b : Fin 3, C3 a a b → a = b by unfold C3; decide) _ _ h'
  exact .inr (edge (pos i) (pos j) (pos k) (line i j k e) he
    ((hr i).trans (hr j).symm) ((hr j).trans (hr k).symm))

theorem rank (h : ∀ (ι : Type) [Fintype ι], Bound (ι → F) V b v)
    (hb : 1 ≤ b) (he : 0 ≤ η) (he' : η ≤ 1 / 2) (hle : η ≤ (1 - 1 / 2 ^ (b + 1)) * v) :
    RankBound V η := by
  intro ι β _ _ _ G w hw x a r inj pos hr line
  let y (i : β) : ι ⊕ Fin b → Fin 3 := Sum.elim (x i) (fun _ => 1)
  apply padded (persist (h (ι ⊕ Fin b)) hb he he' hle r) G w hw y (fun i => Sum.inl (a i))
  · intro i j h'
    exact inj (funext fun k => congrFun h' (Sum.inl k))
  · intro i j
    cases j <;> simp [y, pos]
  · intro i
    rw [← hr i]
    simp only [ones, Finset.card_filter, Fintype.sum_sum_type, y]
    simp [-Finset.sum_boole]
    rfl
  · intro i j k h' t
    cases t with
    | inl a => exact line _ _ _ h' a
    | inr _ => exact C3_diag _

def One (V : Global cap) (η : ℝ) : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] [DecidableEq ι] (w : Word ι → ℝ), (∀ x, 0 ≤ w x) →
    capacity C3 / 3 * S V (η * ∑ x ∈ Finset.univ.filter single, w x)
      (∑ x ∈ Finset.univ.filter binary, w x) ≤ (words ι).price V w

theorem mixed {V : Global cap} (h : One V η) {n : ℕ} (ρ : Fin n → ℝ) (hρ : ∀ i, 0 ≤ ρ i) :
    capacity C3 / 3 * S V (η * ∑ i, ρ i) 1 ≤ ∏ i, K V (1 / 2) (1 / 2) (ρ i) :=
  unequal_of_weighted V (η := η) (fun w hw => h w hw) ρ hρ

end Active

end Shannon.Layer

/-!
## Initial signed price

At the first rank we keep the full signed price of the two equal arms.
-/

namespace Shannon.Axial
open Tensor Target

variable (V : Global cap) {q : ℝ}

def gateValue (q : ℝ) := A V 1 (2 + q) (2 + q)

lemma gate_bounds (hq : 0 ≤ q) (hq' : q ≤ 1) :
    1 ≤ gateValue V q ∧ gateValue V q ≤ 4 :=
  ⟨signed.lower V ![1, 2 + q, 2 + q] 0,
   (Layer.pair_le V zero_lt_one (show 0 < 2 + q by positivity)).trans (by linarith)⟩

end Shannon.Axial
