module

public import Shannon.ActivePrice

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
set_option backward.isDefEq.respectTransparency false

abbrev Flag (E : Type) [AddCommGroup E] [Module F E] := Space E × Space E
abbrev Form (E : Type) [AddCommGroup E] [Module F E] := E →ₗ[F] F

variable {E : Type} [AddCommGroup E] [Module F E]

def hit (a : Form E) (T : Space E) : Prop := ¬ T ≤ a.ker
def cut (a : Form E) (X : Flag E) : Flag E := (X.1 ⊓ a.ker, X.2 ⊓ a.ker)

def Dims [FiniteDimensional F E] (b : ℕ) (X : Flag E) : Prop :=
  X.1 ≤ X.2 ∧ Module.finrank F X.1 = b ∧ Module.finrank F X.2 = b+1

def pair (T : Space E) (x y : E) : Flag E :=
  (adjoin T x,adjoin (adjoin T x) y)

def Edge (X Y Z : Flag E) : Prop :=
  (∃ T x y z, x+y+z = (0:E) ∧ X = (T,adjoin T x) ∧
    Y = (T,adjoin T y) ∧ Z = (T,adjoin T z)) ∨
  (∃ T x y z, X = pair T x y ∧ Y = pair T y z ∧ Z = pair T z x)

theorem Edge.rotate {X Y Z : Flag E} (h : Edge X Y Z) : Edge Y Z X := by
  rcases h with ⟨T,x,y,z,e,rfl,rfl,rfl⟩|⟨T,x,y,z,rfl,rfl,rfl⟩
  · exact .inl ⟨T,y,z,x, by rw [add_comm _ x, ← add_assoc, e], rfl,rfl,rfl⟩
  · exact .inr ⟨T,y,z,x,rfl,rfl,rfl⟩

lemma Edge.next {X Y Z : Flag E} (h : Edge X Y Z) : Y.1 ≤ X.2 := by
  rcases h with ⟨T,x,y,z,e,rfl,rfl,rfl⟩|⟨T,x,y,z,rfl,rfl,rfl⟩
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
  · rintro ⟨x,hx,hx'⟩ e
    exact one_ne_zero (hx'.symm.trans (e hx))

lemma miss {a : Form E} {T : Space E} (h : ¬ hit a T) :
    T ≤ a.ker := not_not.mp h

lemma add_miss {a b : Form E} {T : Space E} (ha : ¬ hit a T) (hb : ¬ hit b T) :
    ¬ hit (a+b) T := by
  intro h
  apply h
  intro x hx
  change a x + b x = 0
  rw [show a x = 0 from miss ha hx, show b x = 0 from miss hb hx, add_zero]

lemma double (x : E) : x+x=0 := by
  have he : (1 : F) + 1 = 0 := by decide
  simpa [add_smul] using congrArg (fun t : F ↦ t • x) he

lemma here (T : Space E) (x : E) : x ∈ adjoin T x :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)

lemma le_adjoin (T : Space E) (x : E) : T ≤ adjoin T x := le_sup_left

lemma adjoin_le {T U : Space E} {x : E} (ht : T ≤ U) (hx : x ∈ U) :
    adjoin T x ≤ U := sup_le ht ((Submodule.span_singleton_le_iff_mem x U).mpr hx)

lemma hit_adjoin {a : Form E} {T : Space E} (ha : ¬ hit a T) {x : E} :
    hit a (adjoin T x) ↔ a x = 1 := by
  refine ⟨fun h => ?_, fun h => hit_iff.mpr ⟨x,here _ _,h⟩⟩
  exact ((show ∀ b : F, b = 0 ∨ b = 1 by decide) _).resolve_left
    (fun he => h (adjoin_le (miss ha) he))

lemma cases_mem {T : Space E} {x v : E} (hv : v ∈ adjoin T x) :
    v ∈ T ∨ ∃ t ∈ T, v = t + x := by
  obtain ⟨t,ht,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rcases (show ∀ r : F, r = 0 ∨ r = 1 by decide) c with rfl | rfl
  · left; simpa
  · exact Or.inr ⟨t,ht,by simp⟩

lemma replace {T : Space E} {v : E} (hv : v ∈ T) (x : E) :
    adjoin T (x + v) = adjoin T x := by
  apply le_antisymm
  · exact adjoin_le (le_adjoin _ _) (Submodule.add_mem _ (here T x) (le_adjoin _ _ hv))
  · refine adjoin_le (le_adjoin _ _) ?_
    simpa only [add_assoc,double,add_zero] using
      (adjoin T (x+v)).add_mem (here _ _) (le_adjoin _ _ hv)

lemma cut_zero (T : Space E) (a : Form E) (x : E) (hx : a x = 0) :
    adjoin T x ⊓ a.ker = adjoin (T ⊓ a.ker) x := by
  apply le_antisymm
  · intro v hv
    have hv' := Submodule.mem_inf.mp hv
    rcases cases_mem hv'.1 with h | ⟨t,ht,rfl⟩
    · exact le_adjoin _ _ (Submodule.mem_inf.mpr ⟨h,hv'.2⟩)
    · have h : a (t+x) = 0 := hv'.2
      rw [map_add,hx,add_zero] at h
      exact Submodule.add_mem _ (le_adjoin _ _ (Submodule.mem_inf.mpr ⟨ht,h⟩)) (here _ _)
  · exact adjoin_le (inf_le_inf_right _ (le_adjoin _ _))
      (Submodule.mem_inf.mpr ⟨here _ _,hx⟩)

lemma cut_one {T : Space E} {a : Form E} {x : E}
    (ht : ¬ hit a T) (hx : a x = 1) : adjoin T x ⊓ a.ker = T := by
  refine le_antisymm ?_ (le_inf (le_adjoin _ _) (miss ht))
  intro v hv
  obtain ⟨h₁,h₂⟩ := Submodule.mem_inf.mp hv
  rcases cases_mem h₁ with h | ⟨t,ht',rfl⟩
  · exact h
  · have e : a (t+x) = 0 := h₂
    rw [map_add, show a t = 0 from miss ht ht',hx,zero_add] at e
    exact (one_ne_zero e).elim

lemma Edge.after_cut {X Y Z : Flag E} {a : Form E} (h : Edge X Y Z)
    (hx : hit a X.1) (hy : hit a Y.1) (hz : hit a Z.1) :
    Edge (cut a X) (cut a Y) (cut a Z) := by
  let g (v x : E) := x + (a x) • v
  have zero (v : E) (hv : a v = 1) (x : E) : a (g v x) = 0 := by
    simp only [g,map_add,map_smul,smul_eq_mul,hv,mul_one,double]
  have eq {T : Space E} {v : E} (h : v ∈ T) (hv : a v = 1) (x : E) :
      adjoin T x ⊓ a.ker = adjoin (T ⊓ a.ker) (g v x) := by
    rw [← cut_zero T a _ (zero v hv x)]
    dsimp only [g]
    rw [replace (T.smul_mem _ h)]
  rcases h with ⟨T,x,y,z,e,rfl,rfl,rfl⟩|⟨T,x,y,z,rfl,rfl,rfl⟩
  · obtain ⟨v,ht,hv⟩ := hit_iff.mp hx
    refine .inl ⟨T ⊓ a.ker,g v x,g v y,g v z,?_,?_,?_,?_⟩
    · have gg : g v (x+y+z) = g v x + g v y + g v z := by
        simp only [g,map_add,add_smul]; abel
      rw [← gg,e]; simp [g]
    all_goals exact Prod.ext rfl (eq (show v ∈ T from ht) hv _)
  · by_cases ha : hit a T
    · obtain ⟨v,ht,hv⟩ := hit_iff.mp ha
      have aux (x y : E) : cut a (pair T x y) = pair (T ⊓ a.ker) (g v x) (g v y) :=
        Prod.ext (eq ht hv x) (by
          change adjoin (adjoin T x) y ⊓ a.ker = _
          rw [eq (le_adjoin T x ht) hv y,eq ht hv x]; rfl)
      exact .inr ⟨T ⊓ a.ker,g v x,g v y,g v z,aux x y,aux y z,aux z x⟩
    · have aux (x y : E) (e : a x = 1) (f : a y = 1) :
          cut a (pair T x y) = (T,adjoin T (y+x)) := by
        refine Prod.ext (cut_one ha e) ?_
        change adjoin (adjoin T x) y ⊓ a.ker = adjoin T (y+x)
        rw [← replace (here T x) y,cut_zero _ a _ (by rw [map_add,e,f]; decide),cut_one ha e]
      have e := (hit_adjoin ha (x := x)).mp hx
      have f := (hit_adjoin ha (x := y)).mp hy
      have g' := (hit_adjoin ha (x := z)).mp hz
      exact .inl ⟨T,y+x,z+y,x+z,by
        rw [show y+x+(z+y)+(x+z) = (x+x)+(y+y)+(z+z) by abel]
        simp [double],aux x y e f,aux y z f g',aux z x g' e⟩

lemma no_common {a : Form E} {T : Space E} {x y z : E} (h : x+y+z=0)
    (ht : ¬hit a T) (hx : hit a (adjoin T x)) (hy : hit a (adjoin T y))
    (hz : hit a (adjoin T z)) : False := by
  have t := congrArg a h
  rw [map_add,map_add,(hit_adjoin ht).mp hx,(hit_adjoin ht).mp hy,
    (hit_adjoin ht).mp hz,map_zero] at t
  exact (by decide : (1:F)+1+1 ≠ 0) t

variable [FiniteDimensional F E]

lemma rank_cut {T : Space E} {a : Form E} {b : ℕ}
    (ht : hit a T) (hb : Module.finrank F T = b+1) :
    Module.finrank F (T ⊓ a.ker : Space E) = b := by
  have he : T.map a = ⊤ := by
    obtain ⟨v,hv,e⟩ := hit_iff.mp ht
    refine top_unique fun c _ => Submodule.mem_map.mpr ⟨c • v,T.smul_mem c hv,?_⟩
    simp [e]
  have h := (a.comp T.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq T,Submodule.map_comap_eq,Submodule.range_subtype,
    he,finrank_top,Module.finrank_self,hb] at h
  omega

lemma Dims.after_cut {b : ℕ} {X : Flag E} {a : Form E} (h : Dims (b+1) X)
    (hx : hit a X.1) : Dims b (cut a X) :=
  ⟨inf_le_inf_right _ h.1,rank_cut hx h.2.1,rank_cut (hx.mono h.1) h.2.2⟩

end Shannon.Layer.Active
