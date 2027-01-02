module

public import Petals.Sound

/-!
# Codes from periodic walks

A suffix has a specified starting state for each description. When
the starting counts lie in A, a weak reading forces all descriptions
equal. Prepending a checked menu preserves this assertion with the
previous phase's set of counts.
-/

@[expose] public section
namespace Shannon.Petals.Five
open Finset

variable {n l : ℕ} {A B : ℕ → Bool}

/-- The nonnegative matrix of one menu, applied to a column vector. -/
def act (L : List (Route n)) (v : State → ℕ) (a : State) : ℕ :=
  (L.map fun r =>
    if r.src = a then (∏ j, (r.tag j).weight) * v r.dst else 0).sum

lemma act_mono (L : List (Route n)) {v w : State → ℕ} (h : ∀ a, v a ≤ w a) (a : State) :
    act L v a ≤ act L w a := by
  induction L with
  | nil => simp [act]
  | cons r rs ih =>
    simp only [act, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (by split <;> [exact Nat.mul_le_mul_left _ (h _); exact le_rfl]) ih

lemma act_mul (L : List (Route n)) (c : ℕ) (v : State → ℕ) (a : State) :
    act L (fun b => c*v b) a = c*act L v a := by
  induction L with
  | nil => simp [act]
  | cons r rs ih =>
    simp only [act, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih,mul_add]
    split <;> ring

structure Suffix (A : ℕ → Bool) (l : ℕ) where
  Id : Type
  finite : Fintype Id
  start : Id → State
  row : Id → Fin l → Mask 9
  code : ∀ x : Fin 5 → Id, A (∑ i, key (start (x i))) →
    (∀ j, Mask.Weak fun i => row (x i) j) → ∀ i d, x i = x d

attribute [instance] Suffix.finite

namespace Suffix

def count (S : Suffix A l) (a : State) : ℕ :=
  Fintype.card {i : S.Id // S.start i = a}

/-- Append one final block to distinguish the terminal state. -/
def terminal (A : ℕ → Bool) : Suffix A 1 where
  Id := State
  finite := inferInstance
  start := id
  row a _ := {a.castLE (by decide)}
  code x _ hw i d := by
    have h := (Mask.full_layer 9 (r := 1) (k := 5) (by decide)).code _
      (fun _ => Mask.mem_full.mpr (card_singleton _)) (hw 0) i d
    exact Fin.castLE_injective (by decide : 3 ≤ 9) (singleton_inj.mp h)

@[simp] lemma count_terminal (a : State) : (terminal A).count a = 1 := by
  unfold count
  let : Unique {i : (terminal A).Id // (terminal A).start i = a} :=
    ⟨⟨⟨a,rfl⟩⟩,fun i => Subtype.ext i.property⟩
  exact Fintype.card_unique

variable (S : Suffix B l) (L : List (Route n))

abbrev Choices (r : Route n) := (j : Fin n) → ↥(r.tag j).masks

abbrev Description :=
  Σ r : ↥L.toFinset, Choices r.val × {i : S.Id // S.start i = r.val.dst}

def prepend (hc : Search.check A B L) : Suffix A (n+l) where
  Id := S.Description L
  finite := inferInstance
  start a := a.1.val.src
  row a := Fin.append (fun j => (a.2.1 j).val) (S.row a.2.2.val)
  code x ha hw := by
    have h₁ (j : Fin n) : Mask.Weak fun i => ((x i).2.1 j).val := by
      simpa only [Fin.append_left] using hw (Fin.castAdd l j)
    have h₂ (j : Fin l) : Mask.Weak fun i => S.row (x i).2.2.val j := by
      simpa only [Fin.append_right] using hw (Fin.natAdd n j)
    obtain ⟨hb,hr⟩ := Search.sound hc (fun i => (x i).1.val)
      (fun i => List.mem_toFinset.mp (x i).1.property) _
      (fun i j => ((x i).2.1 j).property) h₁ ha
    have e (i) := (x i).2.2.property
    have eq := S.code (fun i => (x i).2.2.val) (by simpa only [e] using hb) h₂
    have hdst (i d) : (x i).1.val.dst = (x d).1.val.dst :=
      (e i).symm.trans ((congrArg S.start (eq i d)).trans (e d))
    obtain ⟨r,y,rfl⟩ := same_fiber 0 x (fun i d => Subtype.ext (hr hdst i d))
    intro i d
    have hy : y i = y d := by
      refine Prod.ext (funext fun j => Subtype.ext ?_) (Subtype.ext (eq i d))
      exact (r.val.tag j).layer.code _ (fun p => ((y p).1 j).property) (h₁ j) i d
    simp [hy]

lemma count_prepend (hc : Search.check A B L) (hd : L.Nodup) (a : State) :
    (S.prepend L hc).count a = act L S.count a := by
  rw [count,Fintype.card_subtype,card_filter]
  unfold act
  rw [← List.sum_toFinset _ hd, ← sum_attach L.toFinset]
  change (∑ i : S.Description L, if i.1.val.src = a then 1 else 0) = _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro r _
  by_cases h : r.val.src = a <;> simp [h,Choices,Fintype.card_pi,count]

lemma capacity_bound (S : Suffix A l) (hl : 0 < l) (a : State)
    (h : A (5 * key a)) : (S.count a : ℝ) ≤ thetaSF 5 ^ (l*9) := by
  let I := {i : S.Id // S.start i = a}
  have hc (x : Fin 5 → I) (hw : ∀ j, Mask.Weak fun i => S.row (x i).val j) :
      ∀ i d, x i = x d := by
    have ht : A (∑ i, key (S.start (x i).val)) := by
      simpa only [show ∀ i, S.start (x i).val = a from fun i => (x i).property,
        sum_const,smul_eq_mul,card_univ,Fintype.card_fin] using h
    exact fun i d => Subtype.ext (S.code _ ht hw i d)
  simpa [I,count] using index_bound (ι := I) (α := Fin l × Fin 9)
    (by simp [hl]) (by decide : 2 ≤ 5) (fun i p => Mask.bit (S.row i.val p.1) p.2)
    (fun x h => hc x (fun j c => h (j,c)))

end Suffix
end Shannon.Petals.Five
