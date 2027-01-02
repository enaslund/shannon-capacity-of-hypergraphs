module

public import Shannon.Rooms

@[expose] public section

/-!
# Open conditions on a divided letter

The unwanted equalities involve real parameters on compact intervals.
We exclude the endpoints too when forming an open subset. This allows
the comparison used to price a column to be selected *after* fixing
its first coordinate.
-/

namespace Shannon.Row.Law
noncomputable section
open Set Filter Topology Shannon.Tree

variable (p : Law) (H F : Family)

def lock (q w l : ℝ) (Z : Tree) :=
  w < 2 ∧ ∀ t ∈ Icc (0:ℝ) 2, t ≤ w → head Z = angle (p.request q t) →
    (t < 3*p.D ∧ (2:ℕ) • branch false Z ∈ room H (p.rebate q t)) ∨
    (l < t ∧ p.move (p.request q t) (branch true Z) ∈ room F (p.request q t))

variable {p H F} {q w l : ℝ} {Z : Tree}

lemma lock.guards (a : p.lock H F q w l Z) : p.Guards H F q w l Z := by
  intro t ht h
  rcases a.2 t ⟨ht.1.le,ht.2.le.trans a.1.le⟩ ht.2.le h with ⟨b,c⟩|⟨b,c⟩
  · exact .inl ⟨b,room_sub _ _ c⟩
  · exact .inr ⟨b.le,room_sub _ _ c⟩

lemma lock.covers (a : p.lock H F q w l Z) : p.Covers H F q w Z :=
  fun t ht h => (a.guards t ht h).imp_right And.right

lemma room_pre {ι : Type} [TopologicalSpace ι] {f : ι → ℝ} {g : ι → Tree}
    (hf : Continuous f) (hg : Continuous g) : IsOpen {x | g x ∈ room F (f x)} :=
  isOpen_interior.preimage (hf.prodMk hg)

lemma lock_open {ι : Type} [TopologicalSpace ι] {f g k : ι → ℝ} {X : ι → Tree}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) (hx : Continuous X) :
    IsOpen {x | p.lock H F (f x) (g x) (k x) (X x)} := by
  let I := Icc (0:ℝ) 2
  let t (a : ι × I) := (a.2 : ℝ)
  let Q (a : ι × I) := p.request (f a.1) (t a)
  let R (a : ι × I) := p.rebate (f a.1) (t a)
  have ht : Continuous t := by unfold t; fun_prop
  have hq : Continuous Q := by unfold Q request; fun_prop
  have hr : Continuous R := by unfold R rebate; fun_prop
  have hi : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let D := {a : ι × I | g a.1 < t a ∨ head (X a.1) ≠ angle (Q a) ∨
    (t a < 3*p.D ∧ (2:ℕ) • branch false (X a.1) ∈ room H (R a)) ∨
    (k a.1 < t a ∧ p.move (Q a) (branch true (X a.1)) ∈ room F (Q a))}
  have hd : IsOpen D := by
    apply (isOpen_lt (hg.comp continuous_fst) ht).union
    apply (isOpen_ne_fun (head_cont.comp (hx.comp continuous_fst)) (angle_cont.comp hq)).union
    refine IsOpen.union ((isOpen_lt ht continuous_const).inter (room_pre hr ?_))
      ((isOpen_lt (hk.comp continuous_fst) ht).inter (room_pre hq ?_))
    · fun_prop
    · unfold move; fun_prop
  convert (isOpen_lt hg (continuous_const (y := (2:ℝ)))).inter
    (isClosedMap_fst_of_compactSpace _ hd.isClosed_compl).isOpen_compl using 1
  ext x
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    rintro ⟨⟨x',s⟩,a,rfl⟩
    apply a
    exact or_iff_not_imp_left.mpr fun ht =>
      or_iff_not_imp_left.mpr fun he => k s s.prop (not_lt.mp ht) (not_not.mp he)
  · rintro ⟨h,a⟩
    refine ⟨h,fun s hs e h' => ?_⟩
    by_contra no
    apply a
    refine ⟨(x,⟨s,hs⟩),?_,rfl⟩
    rintro (b|b|b)
    · exact (not_lt.mpr e) b
    · exact b h'
    · exact no b

structure Tight (p : Law) (H F : Family) (r τ h h₀ j z : ℝ) (U : Tree) : Prop where
  view : p.shows r τ j z U
  index : j = 0 ∨ j = 1
  range : z ∈ Ioo 0 2
  cap : j = 1 → twice z < p.edge τ + 12*p.D
  minus : z ≤ τ → p.negTest (room H) r τ z (branch false U)
  plus : j = 1 → p.edge τ ≤ twice z → p.posTest (room H) r τ z (branch false U)
  lo : j = 0 → z ≤ h₀ → p.resume r (p.Q r τ z) U ∈ room F (p.Q r τ z)
  hi : h ≤ z → p.resume (flip r) (p.R r τ z) ((-2:ℤ) • U) ∈ room F (p.R r τ z)

variable {r τ h h₀ j z v : ℝ} {U : Tree}

lemma Tight.endpt (a : p.Tight H F r τ h h₀ j z U)
    (hb : -1 < -1/4-p.E+τ/2) (hv : height v τ ≤ h₀) (h₁ : h₀ < 2)
    (hw : p.C-v < 2) :
    p.lock H F r (p.C-v) (-1) (p.move r U) := by
  refine ⟨hw,?_⟩
  rintro t ⟨ht,_⟩ ht' he
  have hq := a.view.symm.trans he
  have eq : p.request r t - p.Q r τ z = t-1/4-p.E+(τ-z)/2 := by
    unfold request Q β
    ring
  have hu : p.request r t - p.Q r τ z < 1-z/2 := by
    unfold C at ht'
    unfold height at hv
    linarith
  have hl : -(1:ℝ)-z/2 < p.request r t - p.Q r τ z := by linarith
  obtain ⟨hz,hz'⟩ := a.range
  rcases a.index with rfl|rfl
  · rw [add_zero] at hq
    have ha := angle_inj (by linarith) (by linarith) hq
    rw [←ha]
    exact .inr ⟨by linarith,a.lo rfl (by unfold C at ht'; unfold height at hv; linarith)⟩
  · have ha : angle (p.Q r τ z - 1) = angle (p.request r t) := by
      rwa [show p.Q r τ z - 1 = p.Q r τ z + 1 - 2 by ring,map_sub,angle_two,sub_zero]
    have hh := angle_inj (by linarith) (by linarith) ha
    have hr : twice z - p.edge τ = 4*t := by unfold twice edge; linarith
    have hp := a.plus rfl (by linarith)
    unfold posTest at hp
    rw [hr,show 4*t/4=t by ring] at hp
    rw [charge_left]
    exact Or.inl ⟨by linarith [a.cap rfl],hp⟩

lemma Tight.middle (a : p.Tight H F r τ h h₀ j z U)
    (hτ : τ ∈ Icc 0 (3*p.D)) (hv : h ≤ height v τ) (h₁ : v < 1)
    (hl : twice z < 2+2*τ-2*l) :
    p.lock H F (flip r) (2*v) l (p.move (flip r) ((-2:ℤ) • U)) := by
  refine ⟨by linarith,?_⟩
  rintro t ⟨ht,_⟩ ht' he
  have hh := (a.view.middle a.index).symm.trans he
  have eq : p.R r τ z - p.request (flip r) t = 2+τ-z-t := by
    unfold R request flip Q Δ β
    ring
  have ⟨hz,hz'⟩ := a.range
  have ⟨hτ₀,hτ₁⟩ := hτ
  unfold twice at hl
  by_cases hl' : t+z ≤ τ
  · have hq : angle (p.R r τ z - 2) = angle (p.request (flip r) t) := by
      rwa [map_sub,angle_two,sub_zero]
    have ht₀ := angle_inj (by linarith [p.Dsmall]) (by linarith) hq
    have h' : τ-z=t := by linarith
    have htest := a.minus (by linarith)
    unfold negTest at htest
    rw [h'] at htest
    left
    refine ⟨by linarith,?_⟩
    rw [charge_left,map_zsmul,←natCast_zsmul,←mul_smul]
    norm_num at htest ⊢
    exact htest
  · have e := angle_inj (by linarith) (by linarith) hh
    rw [←e]
    right
    exact ⟨by linarith,a.hi (by unfold height at hv; linarith)⟩

end
end Shannon.Row.Law
