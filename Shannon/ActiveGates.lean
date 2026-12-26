module

public import Shannon.ActiveGeometry

@[expose] public section

/-!
# The signed partition with a common selector

The rule χ on subspaces is arbitrary. It is tested on a lower space at
the center, and on the intersection with a kernel in each positive arm.
That these spaces agree on a crossing is the reason the test works.
-/

noncomputable section
namespace Shannon.Layer.Active
open Flags
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {E : Type} [AddCommGroup E] [Module F E]

def Core (a b : Form E) (X : Flag E) : Prop :=
  ¬ hit a X.1 ∧ ¬ hit b X.1 ∧ hit (a+b) X.2

def High (a b : Form E) (X : Flag E) : Prop :=
  hit a X.1 ∧ hit b (X.2 ⊓ a.ker)

def Low (a b : Form E) (χ : Space E → Prop) (X : Flag E) : Prop :=
  ¬ hit a X.2 ∧ hit b X.1 ∧ χ (X.2 ⊓ b.ker)

def Arm (a b : Form E) (χ : Space E → Prop) (X : Flag E) : Prop :=
  High a b X ∨ Low a b χ X

def Read (a b : Form E) (χ : Space E → Prop) (i : Fin 3) (X : Flag E) : Prop :=
  ![Core a b,Arm a b χ,Arm b a χ] i X

variable {a b : Form E} {χ : Space E → Prop} {X Y Z : Flag E}

lemma Core.swap (h : Core a b X) : Core b a X :=
  ⟨h.2.1,h.1,by rw [add_comm]; exact h.2.2⟩

lemma Arm.active (h : Arm a b χ X) (hX : X.1 ≤ X.2) : hit (a+b) X.2 := by
  obtain ⟨x,hx,e⟩ : ∃ x ∈ X.2 ⊓ a.ker, b x = 1 := by
    rcases h with h | h
    · exact hit_iff.mp h.2
    obtain ⟨x,hx,e⟩ := hit_iff.mp h.2.1
    exact ⟨x,Submodule.mem_inf.mpr ⟨hX hx,miss h.1 (hX hx)⟩,e⟩
  obtain ⟨h₁,h₂⟩ := Submodule.mem_inf.mp hx
  exact hit_iff.mpr ⟨x,h₁,by rw [LinearMap.add_apply, show a x = 0 from h₂,e,zero_add]⟩

lemma Read.active {i : Fin 3} (h : Read a b χ i X) (hX : X.1 ≤ X.2) :
    hit (a+b) X.2 := by
  fin_cases i
  · exact (show Core a b X from h).2.2
  · exact Arm.active h hX
  · rw [add_comm]; exact Arm.active h hX

lemma incompatible (e : Edge X Y Z) (h : Core a b X)
    (hy : hit (a+b) Y.2) (g : Core a b Z) :
    False := by
  rcases e with ⟨T,x,y,z,t,rfl,rfl,rfl⟩|⟨T,x,y,z,rfl,rfl,rfl⟩
  · exact no_common t (add_miss h.1 h.2.1) h.2.2 hy g.2.2
  · exact g.2.2 (adjoin_le (miss (add_miss g.1 g.2.1))
      (miss (add_miss h.1 h.2.1) (here T x)))

private lemma forced (e : Edge X Y Z) (h : Core a b X) (p : Arm a b χ Z) :
    χ X.1 ∧ ¬ Core a b Y ∧ ¬ Arm b a χ Y := by
  rcases e with ⟨T,x,y,z,t,rfl,rfl,rfl⟩|⟨T,x,y,z,rfl,rfl,rfl⟩
  · exact (p.elim (fun u => h.1 u.1) (fun u => h.2.1 u.2.1)).elim
  have ha : ¬ hit a T := fun u => h.1 (u.mono (le_adjoin _ _))
  have hb : ¬ hit b T := fun u => h.2.1 (u.mono (le_adjoin _ _))
  have hy : a y + b y = 1 := (hit_adjoin (add_miss h.1 h.2.1)).mp h.2.2
  have hu (d : Form E) (hd : ¬ hit d (adjoin T x)) (hz : hit d (adjoin T z)) :
      (pair T z x).2 ⊓ d.ker = adjoin T x := by
    have ht : ¬ hit d T := fun u => hd (u.mono (le_adjoin _ _))
    have ex : d x = 0 := miss hd (here _ _)
    change adjoin (adjoin T z) x ⊓ d.ker = _
    rw [cut_zero _ _ _ ex,cut_one ht ((hit_adjoin ht).mp hz)]
  rcases p with p | p
  · exact (h.2.1 (show hit b (adjoin T x) from (hu a h.1 p.1) ▸ p.2)).elim
  refine ⟨show χ (adjoin T x) from (hu b h.2.1 p.2.1) ▸ p.2.2, ?_, ?_⟩
  · intro g
    have : a y + b y = 0 := miss (add_miss g.1 g.2.1) (here T y)
    exact zero_ne_one (this.symm.trans hy)
  rintro (u | u)
  · have by' := (hit_adjoin hb (x := y)).mp u.1
    have ay : a y = 0 := add_right_cancel (show a y + b y = 0 + b y by rw [hy,zero_add,by'])
    have az : a z = 0 := miss p.1 (le_adjoin _ _ (here T z))
    exact u.2 (inf_le_left.trans (adjoin_le (adjoin_le (miss ha) ay) az))
  · exact u.1 (p.2.1.mono (Edge.next (show Edge (pair T y z) (pair T z x)
      (pair T x y) from .inr ⟨T,y,z,x,rfl,rfl,rfl⟩)))


lemma coherent {j k : Fin 3} (e : Edge X Y Z) (hx : Core a b X)
    (subY : Y.1 ≤ Y.2) (hy : Read a b χ j Y) (hz : Read a b χ k Z) :
    χ X.1 ∧ j=k ∧ j≠0 := by
  fin_cases k
  · exact (incompatible e hx (hy.active subY) hz).elim
  · obtain ⟨g,nc,na⟩ := forced e hx (show Arm a b χ Z from hz)
    refine ⟨g,?_⟩
    fin_cases j
    · exact (nc hy).elim
    · decide
    · exact (na hy).elim
  · obtain ⟨g,nc,na⟩ := forced e hx.swap (show Arm b a χ Z from hz)
    refine ⟨g,?_⟩
    fin_cases j
    · exact (nc (Core.swap hy)).elim
    · exact (na hy).elim
    · decide

lemma project {i j k : Fin 3} (e : Edge X Y Z)
    (sx : X.1 ≤ X.2) (sy : Y.1 ≤ Y.2) (sz : Z.1 ≤ Z.2)
    (hx : Read a b χ i X) (hy : Read a b χ j Y) (hz : Read a b χ k Z) :
    Ak 2 i j k := by
  have t : ∀ i j k : Fin 3, (i=0 → j=k ∧ j≠0) → (j=0 → k=i ∧ k≠0) →
      (k=0 → i=j ∧ i≠0) → Ak 2 i j k := by unfold Ak; decide
  apply t
  · rintro rfl; exact (coherent e hx sy hy hz).2
  · rintro rfl; exact (coherent e.rotate hy sz hz hx).2
  · rintro rfl; exact (coherent e.rotate.rotate hz sx hx hy).2

lemma Core.noArm (h : Core a b X) (g : Arm a b χ X) : False :=
  g.elim (fun u => h.1 u.1) (fun u => h.2.1 u.2.1)

lemma Core.zero {i : Fin 3} (h : Core a b X) (g : Read a b χ i X) : i = 0 := by
  fin_cases i
  · rfl
  · exact (h.noArm (χ := χ) g).elim
  · exact (h.swap.noArm (χ := χ) g).elim

lemma diagonal {i j k : Fin 3} (hx : Read a b χ i X) (hy : Read a b χ j X)
    (hz : Read a b χ k X) : Ak 2 i j k := by
  by_cases hi : i=0
  · subst i; exact .inl ⟨(Core.zero hx hy).symm, (Core.zero hx hy).trans (Core.zero hx hz).symm⟩
  exact .inr (.inl ⟨hi,fun e => hi (Core.zero (show Read a b χ 0 X from e ▸ hy) hx),fun e => hi (Core.zero (show Read a b χ 0 X from e ▸ hz) hx)⟩)

end Shannon.Layer.Active

