module

public import Shannon.PlaneCharge
public import Shannon.ProjectiveTower

@[expose] public section

/-!
# The normal of a projected binary flag

We index the random rows linearly by a space D. Full rank means that
every nonzero combination hits the upper space. The unique nonzero
combination missing the lower space then labels the projected flag.
-/

noncomputable section
namespace Shannon.Layer.Active.Normal
open Tensor Target Flags Projective
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E D β : Type} [AddCommGroup E] [Module F E] [Finite E]
  [AddCommGroup D] [Module F D] [Fintype D] {G : Model β}
  {L : β → Flag E} {s t r : Finset β} {w : β → ℝ} {V : Global cap}
  {X Y Z : Flag E} {d : ℕ} {A : D →ₗ[F] Form E} {p q u : D}

def full (A : D →ₗ[F] Form E) (U : Space E) := ∀ p, p ≠ 0 → hit (A p) U
def flat (A : D →ₗ[F] Form E) (X : Flag E) := ∀ p, ¬hit (A p) X.1 → ¬hit (A p) X.2
def label (A : D →ₗ[F] Form E) (p : D) (X : Flag E) := full A X.2 ∧ ¬hit (A p) X.1

omit [Fintype D] [Finite E] in
lemma cancel {U : Space E} (h : full A U) (he : ∀ x ∈ U, A p x = A q x) : p = q := by
  by_contra ne
  obtain ⟨x,hx,h'⟩ := hit_iff.mp (h (p-q) (sub_ne_zero.mpr ne))
  rw [map_sub,LinearMap.sub_apply,he x hx,sub_self] at h'
  exact zero_ne_one h'

omit [Fintype D] in
lemma unique (h : Dims d X) (hp : p ≠ 0) (hq : q ≠ 0)
    (x : label A p X) (y : label A q X) : p = q := by
  have eq {r : D} (hr : r ≠ 0) (a : label A r X) :
      X.1 = (X.2 ⊓ (A r).ker : Space E) :=
    Submodule.eq_of_le_of_finrank_eq (le_inf h.1 (miss a.2))
      (h.2.1.trans (rank_cut (a.1 r hr) h.2.2).symm)
  apply cancel x.1
  intro v hv
  have e : A p v = 0 ↔ A q v = 0 := by
    have k := SetLike.ext_iff.mp ((eq hp x).symm.trans (eq hq y)) v
    simpa [Submodule.mem_inf,hv] using k
  exact (show ∀ a b : F, (a=0 ↔ b=0) → a=b by decide) _ _ e

lemma exists_miss (h : Dims d X) (card : Fintype.card D = 2^(d+1))
    (A : D →ₗ[F] Form E) : ∃ p ≠ 0, ¬hit (A p) X.1 := by
  let f (p : D) := (A p).comp X.1.subtype
  have low : Fintype.card (Form X.1) < Fintype.card D := by
    rw [card,Module.card_eq_pow_finrank (K := F) (V := Form X.1),Module.finrank_linearMap,
      Module.finrank_self,h.2.1,Nat.mul_one,show Fintype.card F = 2 from ZMod.card 2]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self d)
  have n : ¬Function.Injective f := fun hf => low.not_ge (Fintype.card_le_of_injective f hf)
  unfold Function.Injective at n
  push Not at n
  obtain ⟨p,q,e,hpq⟩ := n
  refine ⟨p-q,sub_ne_zero.mpr hpq,fun a => a fun v hv => ?_⟩
  change A (p-q) v = 0
  rw [map_sub,LinearMap.sub_apply]
  exact sub_eq_zero.mpr (DFunLike.congr_fun e ⟨v,hv⟩)

omit [Fintype D] [Finite E] in
lemma different (h : Edge X Y Z) (x : label A p X) (y : label A q Y)
    (z : label A u Z) (hp : p ≠ 0) (hq : q ≠ 0) : p ≠ q := by
  rintro rfl
  rcases h with ⟨T,a,b,c,e,rfl,rfl,rfl⟩|⟨T,a,b,c,rfl,rfl,rfl⟩
  · have k := congrArg (A p) e
    rw [map_add,map_add,map_zero,(hit_adjoin x.2).mp (x.1 p hp),
      (hit_adjoin y.2).mp (y.1 p hp),(hit_adjoin x.2).mp (z.1 p hp)] at k
    exact (by decide : (1:F)+1+1≠0) k
  exact x.1 _ hp (adjoin_le (miss x.2) (miss y.2 (here T b)))

omit [Fintype D] in
lemma triangle (h : Edge X Y Z) (dx : Dims d X) (dy : Dims d Y) (dz : Dims d Z)
    (x : label A p X) (y : label A q Y) (z : label A u Z)
    (hp : p ≠ 0) (hq : q ≠ 0) (hu : u ≠ 0) : p+q+u = 0 := by
  have pq := different h x y z hp hq
  have qu := different h.rotate y z x hq hu
  have up := different h.rotate.rotate z x y hu hp
  rcases h with ⟨T,a,b,c,e,rfl,rfl,rfl⟩|⟨T,a,b,c,rfl,rfl,rfl⟩
  · exact False.elim (pq (unique dx hp hq x ⟨x.1,y.2⟩))
  have aux {v : D} {a b : E} (h : Dims d (pair T a b)) (r : label A v (pair T a b))
      (hv : v ≠ 0) {w : D} (hw : w ≠ 0) (e : v ≠ w) (m : T ≤ (A w).ker) :
      A w a = 1 := by
    apply ((show ∀ f : F, f = 0 ∨ f = 1 by decide) _).resolve_left
    exact fun he => e (unique h hv hw r ⟨r.1,fun g => g (adjoin_le m he)⟩)
  have tm {v : D} {a b : E} (r : label A v (pair T a b)) :
      T ≤ (A v).ker := (le_adjoin _ _).trans (miss r.2)
  have ax := aux dx x hp hq pq (tm y)
  have az := aux dx x hp hu up.symm (tm z)
  have bx := aux dy y hq hp pq.symm (tm x)
  have bz := aux dy y hq hu qu (tm z)
  apply cancel x.1
  have hm : ¬hit (A (p+q+u)) T := by
    rw [map_add,map_add]
    exact add_miss (add_miss (fun h => h (tm x)) (fun h => h (tm y))) (fun h => h (tm z))
  have ha : A p a = 0 := miss x.2 (here T a)
  have hb : A q b = 0 := miss y.2 (here T b)
  have ra : a ∈ (A (p+q+u)).ker := by simp [ha,ax,az,double]
  have rb : b ∈ (A (p+q+u)).ker := by simp [hb,bx,bz,double]
  intro v hv
  rw [map_zero,LinearMap.zero_apply]
  exact adjoin_le (adjoin_le (miss hm) ra) rb hv

omit [Fintype D] [Finite E] in
lemma blocked {p : D} (hp : p ≠ 0) (hy : ¬hit (A p) Y.1) (e : Edge X Y Z)
    (x : full A X.2) (y : flat A Y) (z : flat A Z) : False := by
  have h := z p (fun g => y p hy (g.mono e.rotate.next))
  have m := miss (show ¬hit (A p) X.1 from fun g => h (g.mono e.rotate.rotate.next))
  rcases e with ⟨T,a,b,c,k,rfl,rfl,rfl⟩|⟨T,a,b,c,rfl,rfl,rfl⟩
  · have t := congrArg (A p) k
    have hb : A p b = 0 := miss (y p hy) (here T b)
    have hc : A p c = 0 := miss h (here T c)
    simp only [map_add,hb,hc,add_zero,map_zero] at t
    exact x p hp (adjoin_le m t)
  exact x p hp (adjoin_le m (miss hy (here T b)))

lemma apart (card : Fintype.card D = 2^(d+1)) (g : Symm G) (h : Attached G L s t)
    (f : System d G L s) (A : D →ₗ[F] Form E) :
    Apart G (keep L s (flat A) ∪ t) (keep L s (flat A) ∪ t)
      (keep L s (fun X => full A X.2)) := by
  intro i j k hi hj hk e
  obtain ⟨sk,pk⟩ := kept.mp hk
  have mix {i j} (hi : i ∈ t) (hj : j ∈ keep L s (flat A) ∪ t) (e : G.H k i j) : False := by
    obtain ⟨sj,eq⟩ := h.pair sk hi (Finset.union_subset_union_left (subset _ _ _) hj) e
    have hj' := (Finset.mem_union.mp hj).resolve_right (Finset.disjoint_left.mp h.dis sj)
    obtain ⟨p,hp,h'⟩ := exists_miss (f.dims sj) card A
    exact (kept.mp hj').2 p h' (eq ▸ pk p hp)
  rcases Finset.mem_union.mp hi with x|x
  swap
  · exact mix x hj (g.rot (g.rot e))
  rcases Finset.mem_union.mp hj with y|y
  swap
  · exact mix y hi (g.swap (g.rot e))
  obtain ⟨si,pi⟩ := kept.mp x
  obtain ⟨sj,pj⟩ := kept.mp y
  obtain ⟨p,hp,hp'⟩ := exists_miss (f.dims si) card A
  obtain ⟨q,hq,hq'⟩ := exists_miss (f.dims sj) card A
  rcases f.edges sk si sj (g.rot (g.rot e)) with ⟨rfl,_⟩|e|e
  · exact pi p hp' (pk p hp)
  · exact blocked hp hp' e pk pi pj
  exact blocked hq hq' e pk pj pi

end Shannon.Layer.Active.Normal
