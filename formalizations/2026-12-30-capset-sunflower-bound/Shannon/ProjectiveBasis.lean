module

public import Shannon.ProjectiveFlags

@[expose] public section

/-!
# From subspace flags to pairs of vectors

For a flag of dimensions one and two, take the unique nonzero
lower point and either of its two extensions. Both choices of
extension give the same equations modulo the lower.
-/

noncomputable section
namespace Shannon.Layer.Active.Projective
open Flags
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
    {X Y Z : Flag E} {u v w : Label E}

structure BasisAt (X : Flag E) (u : Label E) : Prop where
  dims : Dims 1 X
  here : u.1 ∈ X.1
  nonzero : u.1 ≠ 0
  member : u.2 ∈ X.2
  outside : u.2 ∉ X.1

lemma choose_basis (h : Dims 1 X) : ∃ u, BasisAt X u := by
  obtain ⟨x,hx,a⟩ := X.1.ne_bot_iff.mp fun e => by
    have t := h.2.1
    rw [e,finrank_bot] at t
    contradiction
  have lt : (X.1 : Set E) ⊂ X.2 := by
    refine ⟨h.1,fun q => ?_⟩
    have e : X.1 = X.2 := le_antisymm h.1 q
    have t := h.2.1
    rw [e,h.2.2] at t
    contradiction
  obtain ⟨y,hy,b⟩ := Set.exists_of_ssubset lt
  exact ⟨(x,y),h,hx,a,hy,b⟩

lemma BasisAt.distinct (h : BasisAt X u) : distinct u := by
  refine ⟨h.nonzero,fun e => h.outside ?_,fun e => h.outside ?_⟩
  · rw [e]; exact X.1.zero_mem
  · rw [e]; exact h.here

private lemma BasisAt.lower (h : BasisAt X u) {x : E} (p : x ∈ X.1) :
    x = 0 ∨ x = u.1 := by
  have e : adjoin ⊥ u.1 = X.1 := by
    apply Submodule.eq_of_le_of_finrank_eq (adjoin_le bot_le h.here)
    rw [Flags.rank (show u.1 ∉ (⊥ : Space E) from h.nonzero),finrank_bot,h.dims.2.1]
  rw [← e] at p
  rcases cases_mem p with t|⟨a,b,rfl⟩
  · exact .inl t
  · right; rw [show a=0 from b,zero_add]

private lemma BasisAt.extension (h : BasisAt X u) {x : E} (p : x ∈ X.2) (q : x ∉ X.1) :
    follows u x := by
  have e : adjoin X.1 u.2 = X.2 := by
    apply Submodule.eq_of_le_of_finrank_eq (adjoin_le h.dims.1 h.member)
    rw [Flags.rank h.outside,h.dims.2.1,h.dims.2.2]
  rw [← e] at p
  rcases (cases_mem p).resolve_left q with ⟨t,m,rfl⟩
  rcases h.lower m with rfl|rfl
  · exact .inl (zero_add _)
  · exact .inr rfl

private lemma arrow {T : Space E} {x y z : E}
    (h : BasisAt (pair T x y) u) (g : BasisAt (pair T y z) v) : follows u v.1 := by
  have e : adjoin T y ≤ adjoin (adjoin T x) y :=
    adjoin_le ((le_adjoin _ _).trans (le_adjoin _ _)) (here _ _)
  apply h.extension (e g.here)
  intro a
  have le : adjoin T y ≤ adjoin T x := by
    intro t ht
    rcases g.lower ht with rfl|rfl
    · exact Submodule.zero_mem _
    · exact a
  have k : (pair T x y).2 ≤ (pair T x y).1 := adjoin_le le_rfl (le (here T y))
  have q := h.dims.2.1
  rw [le_antisymm h.dims.1 k,h.dims.2.2] at q
  contradiction

private lemma shift {T : Space E} {x : E} (h : BasisAt (T,adjoin T x) u) :
    ∃ t ∈ T, u.2 = t+x := (cases_mem h.member).resolve_left h.outside

lemma of_edge (a : BasisAt X u) (b : BasisAt Y v) (c : BasisAt Z w) (h : Edge X Y Z) :
    link u v w := by
  rcases h with ⟨T,x,y,z,t,rfl,rfl,rfl⟩|⟨T,x,y,z,rfl,rfl,rfl⟩
  · refine .inl ⟨((a.lower b.here).resolve_left b.nonzero).symm,
      ((a.lower c.here).resolve_left c.nonzero).symm, a.lower ?_⟩
    obtain ⟨i,hi,e⟩ := shift a
    obtain ⟨j,hj,f⟩ := shift b
    obtain ⟨k,hk,g⟩ := shift c
    rw [e,f,g,show i+x+(j+y)+(k+z)=i+j+k+(x+y+z) by ac_rfl,t,add_zero]
    exact T.add_mem (T.add_mem hi hj) hk
  · exact .inr (.inl ⟨arrow a b,arrow b c,arrow c a⟩)

end Shannon.Layer.Active.Projective
