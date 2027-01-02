module

public import F7AP.Score
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Progressions and projection onto a linear label

If a label reads a progression on every edge, one can charge a factor
Θᵈ/7ᵈ to require that label to be constant. The proof groups words by
their difference from an auxiliary code in the d-dimensional space.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five

abbrev K := ZMod 7
scoped instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev NZ := {a : K // a ≠ 0}
abbrev P := K × K
abbrev T := K × K × K
abbrev U := P × P
abbrev B := U × T × P × K

def slot (i : Fin 5) : K := i.val

def bit (b : Bool) : K := if b then 1 else 0

/-- Fourth difference, with coefficients reduced modulo seven. -/
def delta (e : Row Bool) : K :=
  bit (e 0) + 3 * bit (e 1) - bit (e 2) + 3 * bit (e 3) + bit (e 4)

variable {E F : Type} [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

def AP (t : Row E) : Prop := ∃ d : E, ∀ i, t i = t 0 + slot i • d

namespace AP
variable {t u : Row E}

theorem const (a : E) : AP (fun _ => a) := ⟨0, by simp⟩

theorem sub (h : AP t) (g : AP u) : AP (fun i => t i - u i) := by
  obtain ⟨d, h⟩ := h
  obtain ⟨e, g⟩ := g
  refine ⟨d - e, fun i => ?_⟩
  dsimp only
  rw [h i, g i, smul_sub, add_sub_add_comm]

theorem smul (h : AP t) (a : K) : AP (fun i => a • t i) := by
  obtain ⟨d, h⟩ := h
  exact ⟨a • d, fun i => by dsimp only; rw [h i, smul_add, smul_comm]⟩

theorem fst {f : Row (E × F)} (h : AP f) : AP (fun i => (f i).1) := by
  obtain ⟨d, h⟩ := h
  exact ⟨d.1, fun i => congrArg Prod.fst (h i)⟩

theorem snd {f : Row (E × F)} (h : AP f) : AP (fun i => (f i).2) := by
  obtain ⟨d, h⟩ := h
  exact ⟨d.2, fun i => congrArg Prod.snd (h i)⟩

theorem pair (h : AP t) {v : Row F} (g : AP v) : AP (fun i => (t i, v i)) := by
  obtain ⟨d, h⟩ := h
  obtain ⟨e, g⟩ := g
  exact ⟨(d, e), fun i => Prod.ext (h i) (g i)⟩

theorem eval {ι : Type} {f : Row (ι → E)} (h : AP f) (j : ι) : AP (fun i => f i j) := by
  obtain ⟨d, h⟩ := h
  exact ⟨d j, fun i => congrFun (h i) j⟩

theorem pi {ι : Type} {f : Row (ι → E)} (h : ∀ j, AP (fun i => f i j)) : AP f := by
  unfold AP at h
  choose d hd using h
  exact ⟨d, fun i => funext fun j => hd j i⟩

theorem map (h : AP t) (e : E ≃ₗ[K] F) : AP (fun i => e (t i)) := by
  obtain ⟨d, h⟩ := h
  exact ⟨e d, fun i => by dsimp only; rw [h i, map_add, map_smul]⟩

end AP

def space (E : Type) [AddCommGroup E] [Module K E] : Model E := ⟨AP, AP.const⟩
def punctured : Model NZ := (space K).pull Subtype.val
abbrev x := capacity P75

theorem x_pos : 0 < x := zero_lt_one.trans_le (space K).one_le

variable [Fintype E]

/-- The progression relation in any nonzero vector space has the expected power. -/
theorem space_val (E : Type) [AddCommGroup E] [Module K E] [Fintype E]
    [Module.Free K E] [Module.Finite K E] {m : ℕ}
    (dim : Module.finrank K E = m) (hm : 0 < m) : (space E).val = x ^ m := by
  let e := (Module.finBasisOfFinrankEq K E dim).equivFun
  change _ = (space K).val ^ m
  rw [← Model.power_val _ _ hm]
  apply le_antisymm
  · apply Model.map_le _ _ e
    intro t h
    have h' : AP (fun i => e (t i)) := AP.pi h
    change AP t
    simpa using h'.map e.symm
  · apply Model.map_le _ _ e.symm
    intro t h
    have h' : AP (fun i => e.symm (t i)) := h
    have ht : AP t := by simpa using h'.map e
    exact ht.eval

variable {α : Type}

private def lex (Y : Model α) (E : Type) [AddCommGroup E] [Module K E] :
    Model (E × α) where
  edge t := AP (fun i => (t i).1) ∧ (Same (fun i => (t i).1) → Y.edge (fun i => (t i).2))
  diag _ := ⟨AP.const _, fun _ => Y.diag _⟩

/-- Restrict to constant labels at the expense of a density factor. -/
theorem Model.project [Fintype α] (X Y : Model α) (π : α → E)
    (linear : ∀ t, X.edge t → AP (fun i => π (t i)))
    (fiber : ∀ t, X.edge t → Same (fun i => π (t i)) → Y.edge t) :
    (space E).val * Y.val ≤ Fintype.card E * X.val := by
  classical
  refine ((space E).substitute Y (lex Y E) Prod.mk (fun _ _ h => h.1)
    (fun _ _ h => h.2 (fun _ => rfl))).trans ?_
  apply val_le _ (mul_nonneg (Nat.cast_nonneg _) X.nonneg)
  intro n hn C
  rw [mul_pow, ← Nat.cast_pow, ← show Fintype.card (Fin n → E) = Fintype.card E ^ n by simp]
  let δ (a : C.Idx) (j : Fin n) := π (C.word a j).2 - (C.word a j).1
  apply size_fibers C δ
  intro d
  let w (a : {a // δ a = d}) (j) := (C.word a.val j).2
  have hw : IsCode X.edge w := by
    intro t h i
    apply Subtype.ext
    apply C.valid (fun k => (t k).val) _ i
    intro j
    have eq (k) : (C.word (t k).val j).1 = π (w (t k) j) - d j := by
        rw [← show π (w (t k) j) - (C.word (t k).val j).1 = d j from congrFun (t k).property j,
          sub_sub_cancel]
    refine ⟨?_, fun hs => fiber _ (h j) fun k => ?_⟩
    · simp only [eq]
      exact (linear _ (h j)).sub (AP.const _)
    · exact sub_left_inj.mp ((eq k).symm.trans ((hs k).trans (eq 0)))
  exact (show Code X n from ⟨_, w, hw⟩).size_le hn

end Shannon.Five
