module

public import F5Lines.Addition

/-!
# Substitution

A symbol may be replaced by a whole alphabet of at least its weight.
For an independent code on the symbols and an auxiliary factor, the
products over distinct codewords are separated. Add their prices and
apply optimality.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lines
open Box Finset

variable {ι : Type} {G H K : Box} {n : ℕ}

/-- Separate copies inside a host. The maps need only reflect readings. -/
def Separates {X : ι → Box} (f : ∀ i, Map (X i) G) :=
  ∀ (i : Fin 5 → ι) (y : ∀ t, (X (i t)).A),
    G.rel (fun t => (f (i t)).f (y t)) → Flat i

/-- A quotient with specified fibers. -/
structure Cover (G Q : Box) (X : Q.A → Box) where
  cell : ∀ i, Map (X i) G
  proj : ∀ (i : Fin 5 → Q.A) (y : ∀ t, (X (i t)).A),
    G.rel (fun t => (cell (i t)).f (y t)) → Q.rel i

namespace Price
variable (V : Price)

theorem pi_eq (X : Fin n → Box) : V.v (Box.pi X) = ∏ i, V.v (X i) := by
  refine le_antisymm (V.pi_upper X) ?_
  induction n with
  | zero =>
    simpa [Box.pi] using V.letter (Box.pi X) (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    have h := V.mono (Map.cons X)
    rw [V.prod] at h
    exact (mul_le_mul_of_nonneg_left (ih _) (V.nn _)).trans h

theorem pow_eq (G : Box) (n : ℕ) : V.v (G.power n) = V.v G ^ n := by
  simpa [power] using V.pi_eq (fun _ : Fin n => G)

theorem point_eq (a : ℝ) (ha : 0 ≤ a) : V.v (point a ha) = a := by
  refine le_antisymm ((V.total _).trans ?_) (V.letter (point a ha) ())
  change ∑ _ : Unit, a ≤ _
  simp

private theorem parts (X : ι → Box) (s : Finset ι) (key : G.A → ι)
    (tag : ∀ i ∈ s, ∃ f : Map (X i) G, ∀ x, key (f.f x) = i)
    (fixed : ∀ y, G.rel y → Flat (fun t => key (y t))) :
    ∑ i ∈ s, V.v (X i) ≤ V.v G := by
  classical
  induction s using Finset.induction_on generalizing G with
  | empty => simpa using V.nn G
  | @insert i s hi ih =>
    let T := G.sub fun x => key x ∈ s
    obtain ⟨f, hf⟩ := tag i (mem_insert_self ..)
    let cut : Cut (X i) T G :=
      ⟨f, ⟨Subtype.val, fun _ => id, fun _ => le_rfl⟩, fun x => decide (key x = i),
       fun _ h t u => congrArg (fun j => decide (j = i)) (fixed _ h t u),
       fun x => decide_eq_true (hf x),
       fun x => decide_eq_false (fun e => hi (e ▸ x.property))⟩
    rw [sum_insert hi]
    refine (add_le_add le_rfl ?_).trans (V.add cut)
    apply ih (G := T) (fun x => key x.val) _ (fun _ h => fixed _ h)
    intro j hj
    obtain ⟨g, hg⟩ := tag j (mem_insert_of_mem hj)
    exact ⟨⟨fun x => ⟨g.f x, (hg x).symm ▸ hj⟩, g.proj, g.le⟩, hg⟩

theorem separated [Fintype ι] {X : ι → Box} {f : ∀ i, Map (X i) G} (h : Separates f) :
    ∑ i, V.v (X i) ≤ V.v G := by
  let e : (Σ i, (X i).A) → G.A := fun x => (f x.1).f x.2
  apply le_trans _ (V.mono (G.includeMap e))
  apply V.parts (G := G.pull e) X univ (fun x => x.1)
  · exact fun i _ => ⟨⟨fun x => ⟨i, x⟩, (f i).proj, (f i).le⟩, fun _ => rfl⟩
  · exact fun x hx => h (fun t => (x t).1) (fun t => (x t).2) hx

theorem quotient {Q : Box} {X : Q.A → Box} (D : Cover G Q X)
    (h : ∀ i, Q.wt i ≤ V.v (X i)) : V.v Q ≤ V.v G := by
  apply V.optimal Q _ (V.nn G)
  intro n H κ _ w hw
  let Y (i : κ) := Box.pi (fun j : Fin n => X ((w i).1 j)) ⊗₅
    point (H.wt (w i).2) (H.nn _)
  let f (i : κ) : Map (Y i) (G.power n ⊗₅ H) :=
    ⟨fun y => (fun j => (D.cell ((w i).1 j)).f (y.1 j), (w i).2),
     fun _ h => ⟨fun j => (D.cell _).proj _ (h.1 j), trivial⟩,
     fun x => mul_le_mul_of_nonneg_right
       (prod_le_prod₀ (s := univ) (fun j _ => (X ((w i).1 j)).nn (x.1 j))
         (fun j _ => (D.cell _).le (x.1 j))) (H.nn _)⟩
  have hs : Separates f := fun i y hy => hw i
    ⟨fun j => D.proj (fun t => (w (i t)).1 j) (fun t => (y t).1 j) (hy.1 j), hy.2⟩
  rw [← V.pow_eq, ← V.prod]
  apply le_trans _ (V.separated hs)
  refine sum_le_sum fun i _ => ?_
  unfold Y
  rw [V.prod, V.pi_eq, V.point_eq]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (s := univ) (fun j _ => Q.nn ((w i).1 j))
      (fun j _ => h ((w i).1 j))) (H.nn _)

end Price
end Shannon.Lines
