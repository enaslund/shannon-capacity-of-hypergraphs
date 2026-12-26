module

public import Mathlib
public import Shannon.Capacity

@[expose] public section

/-!
# Rank reduction for the one-exception layer

A line of equal rank has a common subspace T and three independent
extra directions x,y,z modulo T. Its lower and upper spaces are cyclic.
When the three images agree at the stopping time, intersecting with
the kernel yields exactly one of the two configurations checked by
the finite four-row projection.
-/

noncomputable section

namespace Shannon.Flags

abbrev F := ZMod 2

variable {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]

abbrev Space (V : Type*) [AddCommGroup V] [Module F V] := Submodule F V

/-- Adjoin one direction to a binary subspace. -/
def adjoin (T : Space V) (x : V) : Space V := T ⊔ F ∙ x

def axes (T : Space V) (x y z : V) : Prop :=
  x ∉ T ∧ y ∉ adjoin T x ∧ z ∉ adjoin (adjoin T x) y

def independent (a b c d : V) : Prop :=
  a ∉ (⊥ : Space V) ∧ axes (adjoin ⊥ a) b c d

def flag (a b c : V) : Space V × Space V :=
  let U := adjoin (adjoin ⊥ a) b
  (U, adjoin U c)

def residual (P : V →ₗ[F] W) (T : Space V) (x y : V) : Space V × Space V :=
  (adjoin T x ⊓ P.ker, adjoin (adjoin T x) y ⊓ P.ker)

private lemma double (x : V) : x + x = 0 := by
  have he : (1 : F) + 1 = 0 := by decide
  simpa [add_smul] using congrArg (fun t : F ↦ t • x) he

private lemma plus (x y : V) : x + y + y = x := by rw [add_assoc,double,add_zero]

private lemma le_adjoin (T : Space V) (x : V) : T ≤ adjoin T x := le_sup_left

private lemma here (T : Space V) (x : V) : x ∈ adjoin T x :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)

private lemma adjoin_le {T U : Space V} {x : V} (ht : T ≤ U) (hx : x ∈ U) :
    adjoin T x ≤ U := sup_le ht ((Submodule.span_singleton_le_iff_mem x U).mpr hx)

private lemma cases_mem {T : Space V} {x v : V} (hv : v ∈ adjoin T x) :
    v ∈ T ∨ ∃ t ∈ T, v = t + x := by
  obtain ⟨t,ht,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rcases (show ∀ r : F, r = 0 ∨ r = 1 by decide) c with rfl | rfl
  · left
    simpa
  · exact Or.inr ⟨t,ht,by simp⟩

private lemma replace {T : Space V} {v : V} (hv : v ∈ T) (x : V) :
    adjoin T (x + v) = adjoin T x := by
  apply le_antisymm
  · exact adjoin_le (le_adjoin _ _) (Submodule.add_mem _ (here T x) (le_adjoin _ _ hv))
  · refine adjoin_le (le_adjoin _ _) ?_
    simpa only [plus] using
      (adjoin T (x+v)).add_mem (here _ _) (le_adjoin _ _ hv)

private lemma nested_replace {T : Space V} {v : V} (hv : v ∈ T) (x y : V) :
    adjoin (adjoin T x) (y+v) = adjoin (adjoin T x) y :=
  replace (le_adjoin T x hv) y

private lemma cut_zero (T : Space V) (P : V →ₗ[F] W) (x : V) (hx : P x = 0) :
    adjoin T x ⊓ P.ker = adjoin (T ⊓ P.ker) x := by
  apply le_antisymm
  · intro v hv
    have hv' := Submodule.mem_inf.mp hv
    rcases cases_mem hv'.1 with h | ⟨t,ht,rfl⟩
    · exact le_adjoin _ _ (Submodule.mem_inf.mpr ⟨h,hv'.2⟩)
    · have h : P (t+x) = 0 := hv'.2
      rw [map_add,hx,add_zero] at h
      exact Submodule.add_mem _ (le_adjoin _ _ (Submodule.mem_inf.mpr ⟨ht,h⟩)) (here _ _)
  · exact adjoin_le (inf_le_inf_right _ (le_adjoin _ _))
      (Submodule.mem_inf.mpr ⟨here _ _,hx⟩)

private lemma cut_out {T : Space V} {P : V →ₗ[F] W} {x : V} (hx : P x ∉ T.map P) :
    adjoin T x ⊓ P.ker = T ⊓ P.ker := by
  refine le_antisymm ?_ (inf_le_inf_right _ (le_adjoin _ _))
  intro v hv
  obtain ⟨h₁,h₂⟩ := Submodule.mem_inf.mp hv
  refine Submodule.mem_inf.mpr ⟨?_,h₂⟩
  rcases cases_mem h₁ with h | ⟨t,ht,rfl⟩
  · exact h
  · exfalso
    apply hx
    refine Submodule.mem_map.mpr ⟨t,ht,?_⟩
    have h : P (t+x) = 0 := h₂
    rw [map_add] at h
    exact add_right_cancel (h.trans (double (P x)).symm)

private lemma same_image {T : Space V} {P : V →ₗ[F] W} {x y : V}
    (hx : P x ∉ T.map P) (h : P x ∈ (adjoin T y).map P) :
    P y ∉ T.map P ∧ ∃ t ∈ T, P (y+t) = P x := by
  obtain ⟨v,hv,hv'⟩ := Submodule.mem_map.mp h
  rcases cases_mem hv with h | ⟨t,ht,rfl⟩
  · exact (hx (Submodule.mem_map.mpr ⟨_,h,hv'⟩)).elim
  refine ⟨?_,t,ht,by rw [add_comm,hv']⟩
  intro hy
  apply hx
  rw [← hv',map_add]
  exact Submodule.add_mem _ (Submodule.mem_map.mpr ⟨_,ht,rfl⟩) hy

private lemma rank [FiniteDimensional F V] {T : Space V} {x : V} (hx : x ∉ T) :
    Module.finrank F (adjoin T x) = Module.finrank F T + 1 := by
  have hn : x ≠ 0 := fun h ↦ hx (by rw [h]; exact T.zero_mem)
  have h := Submodule.finrank_sup_add_finrank_inf_eq T (F ∙ x)
  rw [(Submodule.disjoint_span_singleton_of_notMem hx).eq_bot, finrank_span_singleton hn] at h
  simpa [adjoin] using! h

private lemma next [FiniteDimensional F V] {T U : Space V}
    (h : Module.finrank F T < Module.finrank F U) :
    ∃ x ∈ U, x ∉ T := by
  by_contra! hn
  exact h.not_ge (Submodule.finrank_mono (show U ≤ T from fun _ hx ↦ hn _ hx))

private lemma line_basis [FiniteDimensional F V] {T : Space V} (h : Module.finrank F T = 1) :
    ∃ a : V, a ∉ (⊥ : Space V) ∧ adjoin ⊥ a = T := by
  obtain ⟨a,ha,hn⟩ := next (T := ⊥) (U := T) (by simp [h])
  exact ⟨a,hn,Submodule.eq_of_le_of_finrank_eq (adjoin_le bot_le ha) (by simp [rank hn,h])⟩

private lemma plane_basis [FiniteDimensional F V] {T : Space V} (h : Module.finrank F T = 2) :
    ∃ a b : V, a ∉ (⊥ : Space V) ∧ b ∉ adjoin ⊥ a ∧ adjoin (adjoin ⊥ a) b = T := by
  obtain ⟨a,ha,hn⟩ := next (T := ⊥) (U := T) (by simp [h])
  obtain ⟨b,hb,hn'⟩ := next (T := adjoin ⊥ a) (U := T) (by simp [rank hn,h])
  exact ⟨a,b,hn,hn',Submodule.eq_of_le_of_finrank_eq (adjoin_le (adjoin_le bot_le ha) hb)
    (by simp [rank hn',rank hn,h])⟩

/-- The two alternatives in the paper. The four displayed vectors are
independent in the ambient space, before any further projection. -/
def Classified (X Y Z : Space V × Space V) : Prop :=
  ∃ a b c d : V, independent a b c d ∧
    ((X = flag a b c ∧ Y = flag a b d ∧ Z = flag a b (c+d)) ∨
     (X = flag a b c ∧ Y = flag a c d ∧ Z = flag a d b))

private lemma full {T : Space V} {P : V →ₗ[F] W} {x y : V} (hx : P x = 0) (hy : P y = 0) :
    residual P T x y =
      (adjoin (T ⊓ P.ker) x, adjoin (adjoin (T ⊓ P.ker) x) y) := by
  rw [residual, cut_zero T P x hx, cut_zero _ P y hy, cut_zero T P x hx]

private lemma outside {T : Space V} {P : V →ₗ[F] W} {x y : V} (hx : P x ∉ T.map P)
    (hxy : P x = P y) :
    residual P T x y = (T ⊓ P.ker, adjoin (T ⊓ P.ker) (x+y)) := by
  have h : P (x+y) = 0 := by rw [map_add,hxy,double]
  have h' : adjoin (adjoin T x) y = adjoin (adjoin T x) (x+y) := by
    rw [add_comm x y, replace (here T x)]
  rw [residual, h', cut_zero _ P _ h, cut_out hx]

variable [FiniteDimensional F V]

private lemma classify_full {P : V →ₗ[F] W} {T : Space V} {x y z : V}
    (h : axes T x y z) (hr : Module.finrank F (adjoin T x ⊓ P.ker : Space V) = 2)
    (hx : P x = 0) (hy : P y = 0) (hz : P z = 0) :
    Classified (residual P T x y) (residual P T y z) (residual P T z x) := by
  let U := T ⊓ P.ker
  have hub : U ≤ T := inf_le_left
  have hux : x ∉ U := fun hx ↦ h.1 (hub hx)
  rw [cut_zero _ _ _ hx,rank hux] at hr
  obtain ⟨a,ha,he⟩ := line_basis (T := U) (by omega)
  have hxy : adjoin U x ≤ adjoin T x := adjoin_le (hub.trans (le_adjoin _ _)) (here _ _)
  have hyz : adjoin (adjoin U x) y ≤ adjoin (adjoin T x) y :=
    adjoin_le (hxy.trans (le_adjoin _ _)) (here _ _)
  refine ⟨a,x,y,z,⟨ha,?_⟩,Or.inr ?_⟩
  · rw [he]
    exact ⟨hux,fun hy ↦ h.2.1 (hxy hy),fun hz ↦ h.2.2 (hyz hz)⟩
  · simp only [full hx hy,full hy hz,full hz hx,flag,he,U,and_self]

private lemma classify_outside {P : V →ₗ[F] W} {T : Space V} {x y z : V}
    (h : axes T x y z) (hr : Module.finrank F (adjoin T x ⊓ P.ker : Space V) = 2)
    (hx : P x ∉ T.map P) (hy : P y = P x) (hz : P z = P x) :
    Classified (residual P T x y) (residual P T y z) (residual P T z x) := by
  let U := T ⊓ P.ker
  have hub : U ≤ T := inf_le_left
  rw [cut_out hx] at hr
  obtain ⟨a,b,ha,hb,he⟩ := plane_basis hr
  have hc : x+y ∉ U := by
    intro hc
    apply h.2.1
    exact ((adjoin T x).add_mem_iff_right (here _ _)).mp (le_adjoin _ _ (hub hc))
  have hsup : adjoin U (x+y) ≤ adjoin (adjoin T x) y := by
    refine adjoin_le ((hub.trans (le_adjoin _ _)).trans (le_adjoin _ _)) ?_
    exact Submodule.add_mem _ (le_adjoin _ _ (here _ _)) (here _ _)
  have hd : y+z ∉ adjoin U (x+y) := by
    intro hd
    apply h.2.2
    exact ((adjoin (adjoin T x) y).add_mem_iff_right (here _ _)).mp (hsup hd)
  have hy' : P y ∉ T.map P := by rw [hy]; exact hx
  have hz' : P z ∉ T.map P := by rw [hz]; exact hx
  have he' : (x+y)+(y+z) = z+x := by
    rw [← add_assoc,plus,add_comm]
  refine ⟨a,b,x+y,y+z,⟨ha,?_⟩,Or.inl ?_⟩
  · exact ⟨hb,by rwa [he],by rwa [he]⟩
  · simp only [outside hx hy.symm,outside hy' (hy.trans hz.symm),outside hz' hz,
      flag,he,he',and_self]

omit [FiniteDimensional F V] in
private lemma rebase {P : V →ₗ[F] W} {T : Space V} {x y z u v w : V}
    (h : axes T x y z) (hr : Module.finrank F (adjoin T x ⊓ P.ker : Space V) = 2)
    (hu : u ∈ T) (hv : v ∈ T) (hw : w ∈ T)
    (hc : ∀ a b c, axes T a b c →
      Module.finrank F (adjoin T a ⊓ P.ker : Space V) = 2 →
      a = x+u → b = y+v → c = z+w →
      Classified (residual P T a b) (residual P T b c) (residual P T c a)) :
    Classified (residual P T x y) (residual P T y z) (residual P T z x) := by
  have h' : axes T (x+u) (y+v) (z+w) := by
    unfold axes
    rw [replace hu, nested_replace hv, T.add_mem_iff_left hu,
      (adjoin T x).add_mem_iff_left (le_adjoin _ _ hv),
      (adjoin (adjoin T x) y).add_mem_iff_left (le_adjoin _ _ (le_adjoin _ _ hw))]
    exact h
  have cert := hc _ _ _ h' (by rwa [replace hu]) rfl rfl rfl
  simpa only [residual,replace hu,replace hv,replace hw,
    nested_replace hu,nested_replace hv,nested_replace hw] using cert

/-- At a common stopping time the three projected lower spaces agree.
The image of the common space either contains x's image, or misses it.
In the former case cancel all three images. In the latter, add elements
of T so that the three images coincide in the other coset. -/
theorem classify {P : V →ₗ[F] W} {T : Space V} {x y z : V}
    (h : axes T x y z) (hr : Module.finrank F (adjoin T x ⊓ P.ker : Space V) = 2)
    (hy : (adjoin T y).map P = (adjoin T x).map P)
    (hz : (adjoin T z).map P = (adjoin T x).map P) :
    Classified (residual P T x y) (residual P T y z) (residual P T z x) := by
  by_cases hx : P x ∈ T.map P
  · have inside (q : V) (hq : (adjoin T q).map P = (adjoin T x).map P) :
        P q ∈ T.map P := by
      have mem : P q ∈ (adjoin T x).map P := hq ▸ Submodule.mem_map.mpr ⟨_,here T q,rfl⟩
      obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp mem
      rw [← he]
      rcases cases_mem hv with h' | ⟨t,ht,rfl⟩
      · exact Submodule.mem_map.mpr ⟨_,h',rfl⟩
      rw [map_add]
      exact Submodule.add_mem _ (Submodule.mem_map.mpr ⟨_,ht,rfl⟩) hx
    obtain ⟨u,hu,eu⟩ := Submodule.mem_map.mp hx
    obtain ⟨v,hv,ev⟩ := Submodule.mem_map.mp (inside y hy)
    obtain ⟨w,hw,ew⟩ := Submodule.mem_map.mp (inside z hz)
    apply rebase h hr hu hv hw
    rintro _ _ _ hab hd rfl rfl rfl
    apply classify_full hab hd <;> simp only [map_add,eu,ev,ew,double]
  · have mem : P x ∈ (adjoin T x).map P := Submodule.mem_map.mpr ⟨_,here _ _,rfl⟩
    obtain ⟨_,v,hv,ev⟩ := same_image hx (y := y) (by rwa [hy])
    obtain ⟨_,w,hw,ew⟩ := same_image hx (y := z) (by rwa [hz])
    apply rebase h hr (T.zero_mem) hv hw
    rintro _ _ _ hab hd rfl rfl rfl
    rw [add_zero] at hab hd ⊢
    exact classify_outside hab hd hx ev ew


/-- The projections can be padded to a common codomain. We retain a pair
if both images agree when its lower image first reaches dimension d. -/
structure Retained (P : ℕ → V →ₗ[F] W) (d n : ℕ) (U L : Space V) : Prop where
  first : ∀ m < n, Module.finrank F (U.map (P m)) < d
  stop : Module.finrank F (U.map (P n)) = d
  same : L.map (P n) = U.map (P n)

abbrev Survivor (P : ℕ → V →ₗ[F] W) (d n : ℕ) (T : Space V) (x y : V) :=
  Retained P d n (adjoin T x) (adjoin (adjoin T x) y)

private lemma kernel_dimension (U : Space V) (Q : V →ₗ[F] W) :
    Module.finrank F (U.map Q) + Module.finrank F (U ⊓ Q.ker : Space V) =
      Module.finrank F U := by
  have h := (Q.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq U,Submodule.map_comap_eq,Submodule.range_subtype] at h
  exact h

variable {P : ℕ → V →ₗ[F] W} {T : Space V} {x y z : V} {d n m k : ℕ}

omit [FiniteDimensional F V] in
private lemma Survivor.inclusion (s : Survivor P d n T x y)
    (nested : Antitone (fun i ↦ (P i).ker)) (hm : m ≤ n) :
    (adjoin T y).map (P m) ≤ (adjoin T x).map (P m) := by
  rintro _ hv
  obtain ⟨v,hmv,rfl⟩ := Submodule.mem_map.mp hv
  have hle : adjoin T y ≤ adjoin (adjoin T x) y :=
    adjoin_le ((le_adjoin _ _).trans (le_adjoin _ _)) (here _ _)
  have hn : P n v ∈ (adjoin T x).map (P n) := by
    rw [← s.same]
    exact Submodule.mem_map.mpr ⟨_,hle hmv,rfl⟩
  obtain ⟨u,hu,e⟩ := Submodule.mem_map.mp hn
  have hker : u - v ∈ (P n).ker := by rw [LinearMap.mem_ker,map_sub,e,sub_self]
  have hker' : u - v ∈ (P m).ker := nested hm hker
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at hker'
  exact Submodule.mem_map.mpr ⟨_,hu,hker'⟩

private lemma Survivor.ordered (s : Survivor P d n T x y)
    (r : Survivor P d m T y z) (nested : Antitone (fun i ↦ (P i).ker)) :
    n ≤ m := by
  by_contra! h
  exact (s.first m h).not_ge (r.stop ▸ Submodule.finrank_mono (s.inclusion nested h.le))

/-- Every surviving line has simultaneous stopping times. Rank-nullity
then gives planes in the kernel and the classification applies. -/
theorem surviving_cycle (h : axes T x y z) (hdim : Module.finrank F (adjoin T x) = d+2)
    (nested : Antitone (fun i ↦ (P i).ker))
    (sx : Survivor P d n T x y) (sy : Survivor P d m T y z) (sz : Survivor P d k T z x) :
    n = m ∧ m = k ∧
    Classified (residual (P n) T x y) (residual (P m) T y z) (residual (P k) T z x) := by
  have hx := sx.ordered sy nested
  have hy := sy.ordered sz nested
  have hz := sz.ordered sx nested
  obtain rfl : n = m := by omega
  obtain rfl : n = k := by omega
  have hdim' := kernel_dimension (adjoin T x) (P n)
  rw [sx.stop,hdim] at hdim'
  have i₁ := sx.inclusion nested le_rfl
  have i₂ := sy.inclusion nested le_rfl
  have i₃ := sz.inclusion nested le_rfl
  exact ⟨rfl,rfl,classify h (Nat.add_left_cancel hdim')
    (le_antisymm i₁ (i₃.trans i₂)) (le_antisymm (i₂.trans i₁) i₃)⟩

section Words
local instance wordModule (ι : Type*) : @Module F (ι → F) _ (inferInstance : AddCommGroup (ι → F)).toAddCommMonoid := Pi.Function.module ι F F

variable {ι : Type*} [DecidableEq ι]

/-- The common subspace comes from the positions carrying a 1 in all
three words. Each extra direction is a single coordinate axis. -/
def coordinate (T : Finset ι) : Space (ι → F) where
  carrier := {v | ∀ i ∉ T, v i = 0}
  zero_mem' := by intro i _; rfl
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi,hb i hi]
    rfl
  smul_mem' := by
    intro c a ha i hi
    simp [ha i hi]

def axis (i : ι) : ι → F := Pi.single i 1

theorem adjoin_axis (T : Finset ι) (i : ι) :
    adjoin (coordinate T) (axis i) = coordinate (insert i T) := by
  apply le_antisymm
  · apply adjoin_le
    · intro v hv j hj
      exact hv j (fun he ↦ hj (Finset.mem_insert_of_mem he))
    · intro j hj
      simp only [Finset.mem_insert,not_or] at hj
      simp [axis,hj.1]
  · intro v hv
    refine Submodule.mem_sup.mpr ⟨v - v i • axis i,?_,v i • axis i,
      Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,sub_add_cancel _ _⟩
    intro j hj
    by_cases h : j = i
    · simp [h,axis]
    · have he := hv j (by simp [h,hj])
      simp [axis,h,he]

private lemma axis_out {T : Finset ι} {i : ι} (h : i ∉ T) : axis i ∉ coordinate T := by
  intro hx
  have he := hx i h
  simp [axis] at he

theorem coordinate_axes {T : Finset ι} {i j k : ι} (hi : i ∉ T) (hj : j ∉ T) (hk : k ∉ T)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    axes (coordinate T) (axis i) (axis j) (axis k) := by
  unfold axes
  rw [adjoin_axis,adjoin_axis]
  exact ⟨axis_out hi,axis_out (by simp [hij.symm,hj]),axis_out (by simp [hjk.symm,hki,hk])⟩

variable [Fintype ι]

def ones (x : ι → Fin 3) : Finset ι := Finset.univ.filter (x · = 1)

private lemma card_split (x : ι → Fin 3) (T : Finset ι) {i j : ι} (ij : i ≠ j)
    (hi : i ∉ T) (hj : j ∉ T) (hs : ones x = T ∪ ({i,j} ∩ ones x)) :
    (ones x).card = T.card + (if x i = 1 then 1 else 0) + (if x j = 1 then 1 else 0) := by
  have h (a : ι) : a ∈ ones x ↔ x a = 1 := by simp [ones]
  rw [hs]
  split_ifs with h₁ h₂ h₂
  · have he : ({i,j} : Finset ι) ∩ ones x = {i,j} := by
      ext a
      by_cases e : a = i
      · simp [e,h,h₁]
      by_cases e' : a = j <;> simp [e,e',h,h₂]
    rw [he]
    simp [Finset.union_insert,hi,hj,ij]
  · have he : ({i,j} : Finset ι) ∩ ones x = {i} := by
      ext a
      by_cases e : a = i
      · simp [e,h,h₁]
      by_cases e' : a = j <;> simp [e,e',h,h₂,ij.symm]
    rw [he]
    simp [hi]
  · have he : ({i,j} : Finset ι) ∩ ones x = {j} := by
      ext a
      by_cases e : a = i
      · simp [e,h,h₁,ij]
      by_cases e' : a = j <;> simp [e,e',h,h₂]
    rw [he]
    simp [hj]
  · have he : ({i,j} : Finset ι) ∩ ones x = ∅ := by
      ext a
      by_cases e : a = i
      · simp [e,h,h₁]
      by_cases e' : a = j <;> simp [e,e',h,h₂]
    rw [he]
    simp

private lemma split_ones {w : ι → Fin 3} {i j : ι} {T : Finset ι}
    (hs : T ⊆ ones w) (h : ∀ l ∈ ones w, l ∉ T → l = i ∨ l = j) :
    ones w = T ∪ ({i,j} ∩ ones w) := by
  ext l
  simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
  exact ⟨fun hl ↦ or_iff_not_imp_left.mpr fun hn ↦ ⟨h l hl hn,hl⟩,
    fun he ↦ he.elim (@hs l) And.right⟩

private lemma insert_ones {w : ι → Fin 3} {i j : ι} {T : Finset ι}
    (hs : ones w = T ∪ ({i,j} ∩ ones w)) (hi : w i = 1) (hj : w j ≠ 1) :
    ones w = insert i T := by
  rw [hs]
  ext l
  simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton,ones,
    Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : l = i
  · simp [h,hi]
  by_cases h' : l = j
  · subst l
    simp [h,hj]
  simp [h,h']

/-- Recover the directed three-cycle, up to its orientation. Each word
has exactly one 2, and equal rank means equal numbers of ones. -/
theorem equal_rank {x y z : ι → Fin 3} {i j k : ι}
    (hx : ∀ l, x l = 2 ↔ l = i) (hy : ∀ l, y l = 2 ↔ l = j)
    (hz : ∀ l, z l = 2 ↔ l = k) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (line : ∀ l, C3 (x l) (y l) (z l))
    (hxy : (ones x).card = (ones y).card) (hyz : (ones y).card = (ones z).card) :
    ∃ T : Finset ι, i ∉ T ∧ j ∉ T ∧ k ∉ T ∧
      ((ones x = insert j T ∧ ones y = insert k T ∧ ones z = insert i T) ∨
       (ones x = insert k T ∧ ones y = insert i T ∧ ones z = insert j T)) := by
  let T := ones x ∩ ones y ∩ ones z
  have hi : i ∉ T := by simp [T,ones,(hx i).mpr rfl]
  have hj : j ∉ T := by simp [T,ones,(hy j).mpr rfl]
  have hk : k ∉ T := by simp [T,ones,(hz k).mpr rfl]
  have labels : ∀ a b c : Fin 3, C3 a b c →
      (a = b ∧ b = c) ∨
      ((a = 2 ∨ b = 2 ∨ c = 2) ∧ (a = 1 ∨ b = 1 ∨ c = 1) ∧
        (a ≠ 1 ∨ b ≠ 1) ∧ (b ≠ 1 ∨ c ≠ 1) ∧ (c ≠ 1 ∨ a ≠ 1)) := by
    unfold C3
    decide
  have outside (l : ι) (h : l ∉ T) : (x l = 1 ∨ y l = 1 ∨ z l = 1) →
      l = i ∨ l = j ∨ l = k := by
    simp only [T,ones,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and] at h
    rw [←hx,←hy,←hz]
    rcases labels _ _ _ (line l) with he | he
    · rw [he.1,he.2] at h ⊢
      tauto
    exact fun _ ↦ he.1
  have sx : ones x = T ∪ ({j,k} ∩ ones x) := by
    apply split_ones (Finset.inter_subset_left.trans Finset.inter_subset_left)
    intro l hl hn
    have hs := (Finset.mem_filter.mp hl).2
    have hli : l ≠ i := fun h ↦ (by decide : (1:Fin 3) ≠ 2) (hs.symm.trans ((hx l).mpr h))
    exact (outside l hn (.inl hs)).resolve_left hli
  have sy : ones y = T ∪ ({k,i} ∩ ones y) := by
    apply split_ones (Finset.inter_subset_left.trans Finset.inter_subset_right)
    intro l hl hn
    have hs := (Finset.mem_filter.mp hl).2
    have hlj : l ≠ j := fun h ↦ (by decide : (1:Fin 3) ≠ 2) (hs.symm.trans ((hy l).mpr h))
    have h := outside l hn (.inr (.inl hs))
    tauto
  have sz : ones z = T ∪ ({i,j} ∩ ones z) := by
    apply split_ones Finset.inter_subset_right
    intro l hl hn
    have hs := (Finset.mem_filter.mp hl).2
    have hlk : l ≠ k := fun h ↦ (by decide : (1:Fin 3) ≠ 2) (hs.symm.trans ((hz l).mpr h))
    have h := outside l hn (.inr (.inr hs))
    tauto
  have a := labels _ _ _ (line i)
  have b := labels _ _ _ (line j)
  have c := labels _ _ _ (line k)
  simp [(hx i).mpr rfl, (hy i).not.mpr hij, (hz i).not.mpr hki.symm] at a
  simp [(hy j).mpr rfl, (hx j).not.mpr hij.symm, (hz j).not.mpr hjk] at b
  simp [(hz k).mpr rfl, (hy k).not.mpr hjk.symm, (hx k).not.mpr hki] at c
  have cx := card_split x T hjk hj hk sx
  have cy := card_split y T hki hk hi sy
  have cz := card_split z T hij hi hj sz
  refine ⟨T,hi,hj,hk,?_⟩
  have h : (x j = 1 ∧ x k ≠ 1 ∧ y k = 1 ∧ y i ≠ 1 ∧ z i = 1 ∧ z j ≠ 1) ∨
      (x j ≠ 1 ∧ x k = 1 ∧ y k ≠ 1 ∧ y i = 1 ∧ z i ≠ 1 ∧ z j = 1) := by
    clear * - cx cy cz hxy hyz a b c
    split_ifs at cx cy cz <;> omega
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ | ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  · left
    exact ⟨insert_ones sx h₁ h₂, insert_ones sy h₃ h₄, insert_ones sz h₅ h₆⟩
  · right
    rw [Finset.pair_comm] at sx sy sz
    exact ⟨insert_ones sx h₂ h₁, insert_ones sy h₄ h₃, insert_ones sz h₆ h₅⟩

theorem coordinate_rank (T : Finset ι) :
    Module.finrank F (coordinate T) = T.card := by
  induction T using Finset.induction_on with
  | empty =>
    have h : coordinate (∅ : Finset ι) = ⊥ := by
      apply le_bot_iff.mp
      intro a ha
      change a = 0
      exact funext fun i ↦ ha i (by simp)
    rw [h]
    simp
  | insert i T hi ih =>
    rw [← adjoin_axis,rank (axis_out hi),ih,Finset.card_insert_of_notMem hi]

variable {Q : ℕ → (ι → F) →ₗ[F] W}

/-- Intersect both spaces of a word with the kernel at its own stopping time. -/
def wordFlag (R : (ι → F) →ₗ[F] W) (w : ι → Fin 3) (i : ι) :
    Space (ι → F) × Space (ι → F) :=
  (coordinate (ones w) ⊓ R.ker, adjoin (coordinate (ones w)) (axis i) ⊓ R.ker)

private lemma cycle {x y z : ι → Fin 3} {i j l : ι} {T : Finset ι}
    (h : axes (coordinate T) (axis j) (axis i) (axis l))
    (ex : ones x = insert j T) (ey : ones y = insert i T) (ez : ones z = insert l T)
    (hr : (ones x).card = d+2)
    (nested : Antitone (fun t ↦ (Q t).ker))
    (sx : Retained Q d n (coordinate (ones x)) (adjoin (coordinate (ones x)) (axis i)))
    (sy : Retained Q d m (coordinate (ones y)) (adjoin (coordinate (ones y)) (axis l)))
    (sz : Retained Q d k (coordinate (ones z)) (adjoin (coordinate (ones z)) (axis j))) :
    n = m ∧ m = k ∧
    Classified (wordFlag (Q n) x i) (wordFlag (Q m) y l) (wordFlag (Q k) z j) := by
  unfold wordFlag
  rw [ex] at hr sx ⊢
  rw [ey] at sy ⊢
  rw [ez] at sz ⊢
  simp only [← adjoin_axis] at sx sy sz ⊢
  exact surviving_cycle h (by rw [adjoin_axis,coordinate_rank,hr]) nested sx sy sz

/-- A nonconstant line of retained one-exception words of rank d+2
stops at one time and realizes one of the two cases, up to orientation. -/
theorem surviving_line {x y z : ι → Fin 3} {i j l : ι}
    (hx : ∀ t, x t = 2 ↔ t = i) (hy : ∀ t, y t = 2 ↔ t = j)
    (hz : ∀ t, z t = 2 ↔ t = l)
    (line : ∀ t, C3 (x t) (y t) (z t)) (hne : x ≠ y)
    (rx : (ones x).card = d+2) (ry : (ones y).card = d+2) (rz : (ones z).card = d+2)
    (nested : Antitone (fun t ↦ (Q t).ker))
    (sx : Retained Q d n (coordinate (ones x)) (adjoin (coordinate (ones x)) (axis i)))
    (sy : Retained Q d m (coordinate (ones y)) (adjoin (coordinate (ones y)) (axis j)))
    (sz : Retained Q d k (coordinate (ones z)) (adjoin (coordinate (ones z)) (axis l))) :
    n = m ∧ m = k ∧
    (Classified (wordFlag (Q n) x i) (wordFlag (Q m) y j) (wordFlag (Q k) z l) ∨
     Classified (wordFlag (Q n) x i) (wordFlag (Q k) z l) (wordFlag (Q m) y j)) := by
  have uniq : ∀ a b c : Fin 3, C3 a b c →
      ((a = 2 ∧ b = 2) ∨ (b = 2 ∧ c = 2) ∨ (c = 2 ∧ a = 2)) →
      a = 2 ∧ b = 2 ∧ c = 2 := by unfold C3; decide
  have sep : ¬ (i = j ∨ j = l ∨ l = i) := by
    intro h
    obtain ⟨p, hp⟩ : ∃ p, x p = 2 ∧ y p = 2 ∧ z p = 2 := by
      rcases h with h | h | h
      · exact ⟨i, uniq _ _ _ (line i) (.inl ⟨(hx _).mpr rfl,(hy _).mpr h⟩)⟩
      · exact ⟨j, uniq _ _ _ (line j) (.inr (.inl ⟨(hy _).mpr rfl,(hz _).mpr h⟩))⟩
      · exact ⟨l, uniq _ _ _ (line l) (.inr (.inr ⟨(hz _).mpr rfl,(hx _).mpr h⟩))⟩
    have he : ∀ a b c : Fin 3, C3 a b c → a ≠ 2 → b ≠ 2 → c ≠ 2 → a = b := by
      unfold C3
      decide
    apply hne
    funext q
    by_cases e : q = p
    · rw [e,hp.1,hp.2.1]
    exact he _ _ _ (line q) ((hx q).not.mpr (by rwa [← (hx p).mp hp.1]))
      ((hy q).not.mpr (by rwa [← (hy p).mp hp.2.1]))
      ((hz q).not.mpr (by rwa [← (hz p).mp hp.2.2]))
  obtain ⟨hij,hjl,hli⟩ := (show i ≠ j ∧ j ≠ l ∧ l ≠ i by tauto)
  obtain ⟨T,hi,hj,hl,h⟩ := equal_rank hx hy hz hij hjl hli line
    (rx.trans ry.symm) (ry.trans rz.symm)
  rcases h with ⟨ex,ey,ez⟩ | ⟨ex,ey,ez⟩
  · obtain ⟨h₁,h₂,h₃⟩ := cycle (coordinate_axes hj hi hl hij.symm hli.symm hjl.symm)
      ex ez ey rx nested sx sz sy
    exact ⟨h₁.trans h₂,h₂.symm,Or.inr h₃⟩
  · obtain ⟨h₁,h₂,h₃⟩ := cycle (coordinate_axes hl hi hj hli hij hjl)
      ex ey ez rx nested sx sy sz
    exact ⟨h₁,h₂,Or.inl h₃⟩

end Words

end Shannon.Flags
