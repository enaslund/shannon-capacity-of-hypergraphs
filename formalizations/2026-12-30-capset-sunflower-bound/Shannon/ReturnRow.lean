module

public import Shannon.ReturnPack

@[expose] public section

/-!
# The last row and an extra row on its missed flags
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


variable {a r : Form E} {i j k : β} {X Y Z : Flag E}

def Fresh (a r : Form E) (X : Flag E) : Prop :=
  ¬ hit a X.1 ∧ hit a X.2 ∧ hit r X.1

def joins (a r : Form E) (X : Flag E) : Prop :=
  front a X ∨ (missed a X ∧ front r X)

def pending (a r : Form E) (X : Flag E) : Prop := missed a X ∧ missed r X

def readout (a r : Form E) (X : Flag E) :=
  if front a X then cut a X else if missed a X then cut r X else X

def choose (a : Form E) (X : Flag E) : E :=
  if h : front a X then (hit_iff.mp h).choose else 0


omit [Finite E] in
lemma chosen (h : front a X) : choose a X ∈ X.1 ∧ a (choose a X) = 1 := by
  rw [choose,dite_eq_left h]
  exact (hit_iff.mp h).choose_spec

omit [Finite E] in
lemma Fresh.out (r' : Fresh a r X) : readout a r X = X :=
  (ite_eq_right (show ¬front a X from r'.1)).trans (ite_eq_right fun p => p r'.2.1)

omit [Finite E] in
lemma full (r : Form E) (h : front a X) : readout a r X = cut a X := ite_eq_left h

omit [Finite E] in
lemma blank (r : Form E) (inc : X.1 ≤ X.2) (h : missed a X) : readout a r X = cut r X :=
  (ite_eq_right (show ¬ front a X from fun g => h ((show hit a X.1 from g).mono inc))).trans
    (ite_eq_left h)

omit [Finite E] in
lemma Fresh.separate (h : Fresh a r X) : ¬joins a r X :=
  fun j => j.elim h.1 fun p => p.1 h.2.1

omit [Finite E] in
lemma comm (T : Space E) (x y : E) :
    adjoin (adjoin T x) y = adjoin (adjoin T y) x := by
  unfold adjoin; rw [sup_right_comm]

omit [Finite E] in
lemma pair_join (T : Space E) (x y : E) :
    adjoin (adjoin T x) y = adjoin T x ⊔ adjoin T y := by
  exact le_antisymm (adjoin_le le_sup_left (Submodule.mem_sup_right (here _ _)))
    (sup_le (le_adjoin _ _) (sup_le (le_sup_left.trans le_sup_left) le_sup_right))

omit [Finite E] in
lemma together (T : Space E) (x y : E) (h : ¬hit a T) (hx : a x = 1) (hy : a y = 0) :
    adjoin (adjoin T x) y ⊓ a.ker = adjoin T y := by
  rw [comm,cut_one (fun g => g (adjoin_le (miss h) hy)) hx]

lemma distinct {N : Space E} {y z : E} (dy : Dims (d+1) (pair N y z))
    (h : ¬hit a N) (ez : a z = 1)
    {u v : E} (hu : u ∈ adjoin N y) (au : a u = 1)
    (hv : v ∈ adjoin N z) (av : a v = 1) :
    u+v ∈ (cut a (pair N y z)).2 ∧ u+v ∉ (cut a (pair N y z)).1 := by
  have l := dy.2.1
  have t := dy.2.2
  simp only [pair] at l t
  have uv : a (u+v) = 0 := by rw [map_add,au,av,double]
  refine ⟨Submodule.mem_inf.mpr ⟨?_,uv⟩,?_⟩
  · simp only [pair,pair_join]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hu) (Submodule.mem_sup_right hv)
  intro e
  have vn : v ∈ adjoin N y := by
    have f : u+v ∈ adjoin N y := e.1
    simpa only [← add_assoc,double,zero_add] using Submodule.add_mem _ hu f
  have z' : z ∈ adjoin N y := by
    have eq : v+z ∈ N := by
      rw [← cut_one h ez]
      exact Submodule.mem_inf.mpr ⟨Submodule.add_mem _ hv (here N z),by
        simp only [LinearMap.mem_ker,map_add,av,ez,double]⟩
    simpa only [← add_assoc,double,zero_add] using
      Submodule.add_mem _ vn (le_adjoin N y eq)
  have eq := congrArg (fun W : Space E => Module.finrank F W)
    (le_antisymm (adjoin_le le_rfl z') (le_adjoin _ _))
  have e := t.symm.trans (eq.trans l)
  omega

end Shannon.Layer.Active.Return
