module

public import Shannon.Point

@[expose] public section

/-!
# Binary flags cut by a prescribed row

We need just two incidences. Either the flags have a common lower space
and the three extensions sum to zero, or the upper spaces join consecutive
lower spaces around a cycle. The definition permits all degeneracies that
preserve the dimensions. This lets us cut repeatedly without any choice of
basis for the remaining space.
-/

noncomputable section
namespace Shannon.Layer.Active
open Flags
open scoped Classical

abbrev Flag (E : Type) [AddCommGroup E] [Module F E] := Space E × Space E
abbrev Form (E : Type) [AddCommGroup E] [Module F E] := E →ₗ[F] F

variable {E : Type} [AddCommGroup E] [Module F E]

def hit (a : Form E) (T : Space E) : Prop := ¬ T ≤ a.ker
def cut (a : Form E) (X : Flag E) : Flag E := (X.1 ⊓ a.ker, X.2 ⊓ a.ker)

def Dims [FiniteDimensional F E] (b : ℕ) (X : Flag E) : Prop :=
  X.1 ≤ X.2 ∧ Module.finrank F X.1 = b ∧ Module.finrank F X.2 = b + 1

def pair (T : Space E) (x y : E) : Flag E :=
  (adjoin T x, adjoin (adjoin T x) y)

def Edge (X Y Z : Flag E) : Prop :=
  (∃ T x y z, x + y + z = (0 : E) ∧ X = (T, adjoin T x) ∧
    Y = (T, adjoin T y) ∧ Z = (T, adjoin T z)) ∨
  (∃ T x y z, X = pair T x y ∧ Y = pair T y z ∧ Z = pair T z x)

theorem Edge.rotate {X Y Z : Flag E} (h : Edge X Y Z) : Edge Y Z X := by
  rcases h with ⟨T, x, y, z, e, rfl, rfl, rfl⟩ | ⟨T, x, y, z, rfl, rfl, rfl⟩
  · exact .inl ⟨T, y, z, x, by rw [add_comm _ x, ← add_assoc, e], rfl, rfl, rfl⟩
  · exact .inr ⟨T, y, z, x, rfl, rfl, rfl⟩

lemma Edge.next {X Y Z : Flag E} (h : Edge X Y Z) : Y.1 ≤ X.2 := by
  rcases h with ⟨T, x, y, z, e, rfl, rfl, rfl⟩ | ⟨T, x, y, z, rfl, rfl, rfl⟩
  · exact le_sup_left
  · exact sup_le (le_sup_left.trans le_sup_left) le_sup_right

lemma hit.mono {a : Form E} {T U : Space E} (h : hit a T) (e : T ≤ U) :
    hit a U := fun h' => h (e.trans h')

lemma hit_iff {a : Form E} {T : Space E} :
    hit a T ↔ ∃ x ∈ T, a x = 1 := by
  constructor
  · intro h
    by_contra! e
    apply h
    intro x hx
    exact ((show ∀ b : F, b = 0 ∨ b = 1 by decide) _).resolve_right (e x hx)
  · rintro ⟨x, hx, hx'⟩ e
    exact one_ne_zero (hx'.symm.trans (e hx))

lemma miss {a : Form E} {T : Space E} (h : ¬ hit a T) :
    T ≤ a.ker := not_not.mp h

lemma add_miss {a b : Form E} {T : Space E} (ha : ¬ hit a T) (hb : ¬ hit b T) :
    ¬ hit (a + b) T := by
  intro h
  apply h
  intro x hx
  change a x + b x = 0
  rw [show a x = 0 from miss ha hx, show b x = 0 from miss hb hx, add_zero]

lemma double (x : E) : x + x = 0 := by
  have he : (1 : F) + 1 = 0 := by decide
  simpa [add_smul] using congrArg (fun t : F ↦ t • x) he

lemma here (T : Space E) (x : E) : x ∈ adjoin T x :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)

lemma le_adjoin (T : Space E) (x : E) : T ≤ adjoin T x := le_sup_left

lemma adjoin_le {T U : Space E} {x : E} (ht : T ≤ U) (hx : x ∈ U) :
    adjoin T x ≤ U := sup_le ht ((Submodule.span_singleton_le_iff_mem x U).mpr hx)

lemma hit_adjoin {a : Form E} {T : Space E} (ha : ¬ hit a T) {x : E} :
    hit a (adjoin T x) ↔ a x = 1 := by
  refine ⟨fun h => ?_, fun h => hit_iff.mpr ⟨x, here _ _, h⟩⟩
  exact ((show ∀ b : F, b = 0 ∨ b = 1 by decide) _).resolve_left
    (fun he => h (adjoin_le (miss ha) he))

lemma cases_mem {T : Space E} {x v : E} (hv : v ∈ adjoin T x) :
    v ∈ T ∨ ∃ t ∈ T, v = t + x := by
  obtain ⟨t, ht, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rcases (show ∀ r : F, r = 0 ∨ r = 1 by decide) c with rfl | rfl
  · left; simpa
  · exact Or.inr ⟨t, ht, by simp⟩

lemma replace {T : Space E} {v : E} (hv : v ∈ T) (x : E) :
    adjoin T (x + v) = adjoin T x := by
  apply le_antisymm
  · exact adjoin_le (le_adjoin _ _) (Submodule.add_mem _ (here T x) (le_adjoin _ _ hv))
  · refine adjoin_le (le_adjoin _ _) ?_
    simpa only [add_assoc, double, add_zero] using
      (adjoin T (x + v)).add_mem (here _ _) (le_adjoin _ _ hv)

lemma cut_zero (T : Space E) (a : Form E) (x : E) (hx : a x = 0) :
    adjoin T x ⊓ a.ker = adjoin (T ⊓ a.ker) x := by
  apply le_antisymm
  · intro v hv
    have hv' := Submodule.mem_inf.mp hv
    rcases cases_mem hv'.1 with h | ⟨t, ht, rfl⟩
    · exact le_adjoin _ _ (Submodule.mem_inf.mpr ⟨h, hv'.2⟩)
    · have h : a (t + x) = 0 := hv'.2
      rw [map_add, hx, add_zero] at h
      exact Submodule.add_mem _ (le_adjoin _ _ (Submodule.mem_inf.mpr ⟨ht, h⟩)) (here _ _)
  · exact adjoin_le (inf_le_inf_right _ (le_adjoin _ _))
      (Submodule.mem_inf.mpr ⟨here _ _, hx⟩)

lemma cut_one {T : Space E} {a : Form E} {x : E}
    (ht : ¬ hit a T) (hx : a x = 1) : adjoin T x ⊓ a.ker = T := by
  refine le_antisymm ?_ (le_inf (le_adjoin _ _) (miss ht))
  intro v hv
  obtain ⟨h₁, h₂⟩ := Submodule.mem_inf.mp hv
  rcases cases_mem h₁ with h | ⟨t, ht', rfl⟩
  · exact h
  · have e : a (t + x) = 0 := h₂
    rw [map_add, show a t = 0 from miss ht ht', hx, zero_add] at e
    exact (one_ne_zero e).elim

lemma Edge.after_cut {X Y Z : Flag E} {a : Form E} (h : Edge X Y Z)
    (hx : hit a X.1) (hy : hit a Y.1) (hz : hit a Z.1) :
    Edge (cut a X) (cut a Y) (cut a Z) := by
  let g (v x : E) := x + (a x) • v
  have zero (v : E) (hv : a v = 1) (x : E) : a (g v x) = 0 := by
    simp only [g, map_add, map_smul, smul_eq_mul, hv, mul_one, double]
  have eq {T : Space E} {v : E} (h : v ∈ T) (hv : a v = 1) (x : E) :
      adjoin T x ⊓ a.ker = adjoin (T ⊓ a.ker) (g v x) := by
    rw [← cut_zero T a _ (zero v hv x)]
    dsimp only [g]
    rw [replace (T.smul_mem _ h)]
  rcases h with ⟨T, x, y, z, e, rfl, rfl, rfl⟩ | ⟨T, x, y, z, rfl, rfl, rfl⟩
  · obtain ⟨v, ht, hv⟩ := hit_iff.mp hx
    refine .inl ⟨T ⊓ a.ker, g v x, g v y, g v z, ?_, ?_, ?_, ?_⟩
    · have gg : g v (x + y + z) = g v x + g v y + g v z := by
        simp only [g, map_add, add_smul]; abel
      rw [← gg, e]; simp [g]
    all_goals exact Prod.ext rfl (eq (show v ∈ T from ht) hv _)
  · by_cases ha : hit a T
    · obtain ⟨v, ht, hv⟩ := hit_iff.mp ha
      have aux (x y : E) : cut a (pair T x y) = pair (T ⊓ a.ker) (g v x) (g v y) :=
        Prod.ext (eq ht hv x) (by
          change adjoin (adjoin T x) y ⊓ a.ker = _
          rw [eq (le_adjoin T x ht) hv y, eq ht hv x]; rfl)
      exact .inr ⟨T ⊓ a.ker, g v x, g v y, g v z, aux x y, aux y z, aux z x⟩
    · have aux (x y : E) (e : a x = 1) (f : a y = 1) :
          cut a (pair T x y) = (T, adjoin T (y + x)) := by
        refine Prod.ext (cut_one ha e) ?_
        change adjoin (adjoin T x) y ⊓ a.ker = adjoin T (y + x)
        rw [← replace (here T x) y, cut_zero _ a _ (by rw [map_add, e, f]; decide), cut_one ha e]
      have e := (hit_adjoin ha (x := x)).mp hx
      have f := (hit_adjoin ha (x := y)).mp hy
      have g' := (hit_adjoin ha (x := z)).mp hz
      exact .inl ⟨T, y + x, z + y, x + z, by
        rw [show y + x + (z + y) + (x + z) = (x + x) + (y + y) + (z + z) by abel]
        simp [double], aux x y e f, aux y z f g', aux z x g' e⟩

lemma no_common {a : Form E} {T : Space E} {x y z : E} (h : x + y + z = 0)
    (ht : ¬hit a T) (hx : hit a (adjoin T x)) (hy : hit a (adjoin T y))
    (hz : hit a (adjoin T z)) : False := by
  have t := congrArg a h
  rw [map_add, map_add, (hit_adjoin ht).mp hx, (hit_adjoin ht).mp hy,
    (hit_adjoin ht).mp hz, map_zero] at t
  exact (by decide : (1 : F) + 1 + 1 ≠ 0) t

variable [FiniteDimensional F E]

private lemma cut_rank (T : Space E) (a : Form E) :
    Module.finrank F (T.map a) + Module.finrank F (T ⊓ a.ker : Space E) =
      Module.finrank F T := by
  have h := (a.comp T.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq T, Submodule.map_comap_eq, Submodule.range_subtype] at h
  exact h

/-- A cut removes at most one dimension. -/
lemma rank_cut_ge {T : Space E} (a : Form E) {b : ℕ} (h : b + 1 ≤ Module.finrank F T) :
    b ≤ Module.finrank F (T ⊓ a.ker : Space E) := by
  have h₁ := (T.map a).finrank_le
  rw [Module.finrank_self] at h₁
  have h₂ := cut_rank T a
  omega

lemma rank_cut {T : Space E} {a : Form E} {b : ℕ}
    (ht : hit a T) (hb : Module.finrank F T = b + 1) :
    Module.finrank F (T ⊓ a.ker : Space E) = b := by
  have he : T.map a = ⊤ := by
    obtain ⟨v, hv, e⟩ := hit_iff.mp ht
    refine top_unique fun c _ => Submodule.mem_map.mpr ⟨c • v, T.smul_mem c hv, ?_⟩
    simp [e]
  have h := cut_rank T a
  rw [he, finrank_top, Module.finrank_self, hb] at h
  omega

lemma Dims.after_cut {b : ℕ} {X : Flag E} {a : Form E} (h : Dims (b + 1) X)
    (hx : hit a X.1) : Dims b (cut a X) :=
  ⟨inf_le_inf_right _ h.1, rank_cut hx h.2.1, rank_cut (hx.mono h.1) h.2.2⟩

end Shannon.Layer.Active

/-!
## A signed partition with one selector

The test uses two linear forms a and b. It assigns a flag to the
center or to one of two arms, which are exchanged by swapping a and b.
The same predicate χ selects subspaces in all three cases. The test
uses the lower space at the center and a kernel intersection in each
arm. These subspaces agree for a weak triple crossing the parts.
-/

namespace Shannon.Layer.Active
open Flags
open scoped Classical
variable {E : Type} [AddCommGroup E] [Module F E]

def Core (a b : Form E) (X : Flag E) : Prop :=
  ¬ hit a X.1 ∧ ¬ hit b X.1 ∧ hit (a + b) X.2

def High (a b : Form E) (X : Flag E) : Prop :=
  hit a X.1 ∧ hit b (X.2 ⊓ a.ker)

def Low (a b : Form E) (χ : Space E → Prop) (X : Flag E) : Prop :=
  ¬ hit a X.2 ∧ hit b X.1 ∧ χ (X.2 ⊓ b.ker)

def Arm (a b : Form E) (χ : Space E → Prop) (X : Flag E) : Prop :=
  High a b X ∨ Low a b χ X

def Read (a b : Form E) (χ : Space E → Prop) (i : Fin 3) (X : Flag E) : Prop :=
  ![Core a b, Arm a b χ, Arm b a χ] i X

variable {a b : Form E} {χ : Space E → Prop} {X Y Z : Flag E}

lemma Core.swap (h : Core a b X) : Core b a X :=
  ⟨h.2.1, h.1, by rw [add_comm]; exact h.2.2⟩

lemma Arm.active (h : Arm a b χ X) (hX : X.1 ≤ X.2) : hit (a + b) X.2 := by
  obtain ⟨x, hx, e⟩ : ∃ x ∈ X.2 ⊓ a.ker, b x = 1 := by
    rcases h with h | h
    · exact hit_iff.mp h.2
    obtain ⟨x, hx, e⟩ := hit_iff.mp h.2.1
    exact ⟨x, Submodule.mem_inf.mpr ⟨hX hx, miss h.1 (hX hx)⟩, e⟩
  obtain ⟨h₁, h₂⟩ := Submodule.mem_inf.mp hx
  exact hit_iff.mpr ⟨x, h₁, by rw [LinearMap.add_apply, show a x = 0 from h₂, e, zero_add]⟩

lemma Read.active {i : Fin 3} (h : Read a b χ i X) (hX : X.1 ≤ X.2) :
    hit (a + b) X.2 := by
  fin_cases i
  · exact (show Core a b X from h).2.2
  · exact Arm.active h hX
  · rw [add_comm]; exact Arm.active h hX

lemma incompatible (e : Edge X Y Z) (h : Core a b X)
    (hy : hit (a + b) Y.2) (g : Core a b Z) :
    False := by
  rcases e with ⟨T, x, y, z, t, rfl, rfl, rfl⟩|⟨T, x, y, z, rfl, rfl, rfl⟩
  · exact no_common t (add_miss h.1 h.2.1) h.2.2 hy g.2.2
  · exact g.2.2 (adjoin_le (miss (add_miss g.1 g.2.1))
      (miss (add_miss h.1 h.2.1) (here T x)))

private lemma forced (e : Edge X Y Z) (h : Core a b X) (p : Arm a b χ Z) :
    χ X.1 ∧ ¬ Core a b Y ∧ ¬ Arm b a χ Y := by
  rcases e with ⟨T, x, y, z, t, rfl, rfl, rfl⟩|⟨T, x, y, z, rfl, rfl, rfl⟩
  · exact (p.elim (fun u => h.1 u.1) (fun u => h.2.1 u.2.1)).elim
  have ha : ¬ hit a T := fun u => h.1 (u.mono (le_adjoin _ _))
  have hb : ¬ hit b T := fun u => h.2.1 (u.mono (le_adjoin _ _))
  have hy : a y + b y = 1 := (hit_adjoin (add_miss h.1 h.2.1)).mp h.2.2
  have hu (d : Form E) (hd : ¬ hit d (adjoin T x)) (hz : hit d (adjoin T z)) :
      (pair T z x).2 ⊓ d.ker = adjoin T x := by
    have ht : ¬ hit d T := fun u => hd (u.mono (le_adjoin _ _))
    have ex : d x = 0 := miss hd (here _ _)
    change adjoin (adjoin T z) x ⊓ d.ker = _
    rw [cut_zero _ _ _ ex, cut_one ht ((hit_adjoin ht).mp hz)]
  rcases p with p | p
  · exact (h.2.1 (show hit b (adjoin T x) from (hu a h.1 p.1) ▸ p.2)).elim
  refine ⟨show χ (adjoin T x) from (hu b h.2.1 p.2.1) ▸ p.2.2, ?_, ?_⟩
  · intro g
    have : a y + b y = 0 := miss (add_miss g.1 g.2.1) (here T y)
    exact zero_ne_one (this.symm.trans hy)
  rintro (u | u)
  · have by' := (hit_adjoin hb (x := y)).mp u.1
    have ay : a y = 0 := add_right_cancel (show a y + b y = 0 + b y by rw [hy, zero_add, by'])
    have az : a z = 0 := miss p.1 (le_adjoin _ _ (here T z))
    exact u.2 (inf_le_left.trans (adjoin_le (adjoin_le (miss ha) ay) az))
  · exact u.1 (p.2.1.mono (Edge.next (show Edge (pair T y z) (pair T z x)
      (pair T x y) from .inr ⟨T, y, z, x, rfl, rfl, rfl⟩)))

lemma coherent {j k : Fin 3} (e : Edge X Y Z) (hx : Core a b X)
    (subY : Y.1 ≤ Y.2) (hy : Read a b χ j Y) (hz : Read a b χ k Z) :
    χ X.1 ∧ j = k ∧ j ≠ 0 := by
  fin_cases k
  · exact (incompatible e hx (hy.active subY) hz).elim
  · obtain ⟨g, nc, na⟩ := forced e hx (show Arm a b χ Z from hz)
    refine ⟨g, ?_⟩
    fin_cases j
    · exact (nc hy).elim
    · decide
    · exact (na hy).elim
  · obtain ⟨g, nc, na⟩ := forced e hx.swap (show Arm b a χ Z from hz)
    refine ⟨g, ?_⟩
    fin_cases j
    · exact (nc (Core.swap hy)).elim
    · exact (na hy).elim
    · decide

lemma project {i j k : Fin 3} (e : Edge X Y Z)
    (sx : X.1 ≤ X.2) (sy : Y.1 ≤ Y.2) (sz : Z.1 ≤ Z.2)
    (hx : Read a b χ i X) (hy : Read a b χ j Y) (hz : Read a b χ k Z) :
    Ak 2 i j k := by
  have t : ∀ i j k : Fin 3, (i = 0 → j = k ∧ j ≠ 0) → (j = 0 → k = i ∧ k ≠ 0) →
      (k = 0 → i = j ∧ i ≠ 0) → Ak 2 i j k := by unfold Ak; decide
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
  by_cases hi : i = 0
  · subst i
    exact .inl ⟨(Core.zero hx hy).symm, (Core.zero hx hy).trans (Core.zero hx hz).symm⟩
  have nonzero {r : Fin 3} (h : Read a b χ r X) : r ≠ 0 := by
    rintro rfl
    exact hi (Core.zero h hx)
  exact .inr (.inl ⟨hi, nonzero hy, nonzero hz⟩)

end Shannon.Layer.Active
