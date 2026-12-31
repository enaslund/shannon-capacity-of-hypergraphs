module

public import Shannon.MarkedRank

@[expose] public section

/-!
# The signed placement of marks

On a coordinate ray the two matched flags have a single positive label
in common. A mark with full image is copied into both high parts.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
variable {T : Graph}
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u r : Finset β} {w : β → ℝ}
  {V : Global T} {d : ℕ}

def Ray (a b : Form E) (X : Flag E) : Prop :=
  (hit a X.1 ∧ ¬hit b X.1) ∨ (hit b X.1 ∧ ¬hit a X.1)

def Full (a b : Form E) (X : Flag E) : Prop :=
  hit a X.1 ∧ hit b (X.1 ⊓ a.ker)

def gate (a b : Form E) (i : Fin 3) : Flag E → Prop :=
  ![Ray a b,Full a b,Full b a] i

variable {X Y : Flag E} {a b : Form E} {χ : Space E → Prop} {i j k : Fin 3}

omit [Finite E] in
lemma gate.active (h : gate a b i X) : hit (a+b) X.1 := by
  have pos {c d : Form E} (p : Full c d X) : hit (c+d) X.1 :=
    Arm.active (χ := fun _ => True) (X := (X.1,X.1)) (.inl p) le_rfl
  have ray {c d : Form E} (hc : hit c X.1) (hd : ¬hit d X.1) : hit (c+d) X.1 := by
    obtain ⟨x,hx,e⟩ := hit_iff.mp hc
    exact hit_iff.mpr ⟨x,hx,by rw [LinearMap.add_apply,e,miss hd hx,add_zero]⟩
  fin_cases i
  · rcases (show Ray a b X from h) with ⟨p,q⟩|⟨p,q⟩
    · exact ray p q
    · rw [add_comm]; exact ray p q
  · exact pos h
  · rw [add_comm]; exact pos h

omit [Finite E] in
lemma gate.noCore (h : gate a b i X) (e : X.1 = Y.1) (g : Core a b Y) : False :=
  (add_miss g.1 g.2.1) (e ▸ h.active)

omit [Finite E] in
lemma Ray.exclusive (h : Ray a b X) (xy : X.1 = Y.1) (hy : Y.1 ≤ Y.2) (g : Arm a b χ Y)
    (q : Arm b a χ Y) : False := by
  unfold Ray at h
  rw [xy] at h
  rcases g with g|g <;> rcases q with q|q
  · exact h.elim (fun w => w.2 q.1) (fun w => w.2 g.1)
  · exact q.1 (g.2.mono inf_le_left)
  · exact g.1 (q.2.mono inf_le_left)
  · exact g.1 (q.2.1.mono hy)

omit [Finite E] in
lemma gate.pair (h : gate a b i X) (xy : X.1 = Y.1) (hy : Y.1 ≤ Y.2)
    (p : Read a b χ j Y) (q : Read a b χ k Y) : Ak 2 i j k := by
  have jp : j ≠ 0 := by rintro rfl; exact h.noCore xy p
  have kp : k ≠ 0 := by rintro rfl; exact h.noCore xy q
  by_cases hi : i=0
  · subst i
    have u : Ray a b X := h
    refine .inr (.inr (.inl ⟨rfl,?_⟩))
    fin_cases j
    · exact (jp rfl).elim
    · fin_cases k
      · exact (kp rfl).elim
      · rfl
      · exact (u.exclusive (χ := χ) xy hy p q).elim
    · fin_cases k
      · exact (kp rfl).elim
      · exact (u.exclusive (χ := χ) xy hy q p).elim
      · rfl
  · exact .inr (.inl ⟨hi,jp,kp⟩)

omit [Finite E] in
lemma gate.diag (h : gate a b i X) (p : gate a b j X) (q : gate a b k X) :
    Ak 2 i j k := by
  have miss' {c d : Form E} (r : Ray c d X) (f : Full c d X) : False :=
    r.elim (fun u => u.2 (f.2.mono inf_le_left)) (fun u => u.2 f.1)
  have zero {l : Fin 3} (r : Ray a b X) (f : gate a b l X) : l=0 := by
    fin_cases l
    · rfl
    · exact (miss' r f).elim
    · exact (miss' (c := b) (d := a) (Or.symm r) f).elim
  by_cases hi : i=0
  · subst i; exact .inl ⟨(zero h p).symm,(zero h p).trans (zero h q).symm⟩
  exact .inr (.inl ⟨hi,by rintro rfl; exact hi (zero p h),by rintro rfl; exact hi (zero q h)⟩)

def placed (L : β → Flag E) (s m : Finset β) (a b : Form E) (χ : Space E → Prop)
    (i : Fin 3) := keep L s (part a b χ i) ∪ keep L m (gate a b i)

lemma Marked.project (h : Marked d G L s m) {x y z : β}
    (hx : x ∈ placed L s m a b χ i) (hy : y ∈ placed L s m a b χ j)
    (hz : z ∈ placed L s m a b χ k) (e : G.H x y z) : Ak 2 i j k := by
  have status {x i} (hx : x ∈ placed L s m a b χ i) :
      (x ∈ s ∧ Read a b χ i (L x)) ∨ (x ∈ m ∧ gate a b i (L x)) :=
    (Finset.mem_union.mp hx).imp (fun p => ⟨(kept.mp p).1,(kept.mp p).2.1⟩) kept.mp
  have mem {x i} (hx : x ∈ placed L s m a b χ i) : x ∈ s ∪ m :=
    Finset.union_subset_union (subset _ _ _) (subset _ _ _) hx
  have mark {x y z i j k} (mx : x ∈ m) (p : gate a b i (L x))
      (hy : y ∈ placed L s m a b χ j) (hz : z ∈ placed L s m a b χ k)
      (g : Around G x y z) : Ak 2 i j k := by
    rcases h.pair mx (mem hy) (mem hz) g with ⟨rfl,rfl⟩|⟨sy,sz,xy,yz⟩
    · exact p.diag ((status hy).resolve_left fun w => h.dis w.1 mx).2
        ((status hz).resolve_left fun w => h.dis w.1 mx).2
    · have r := ((status hy).resolve_right fun w => h.dis sy w.1).2
      have q := ((status hz).resolve_right fun w => h.dis sz w.1).2
      rw [← yz] at q
      exact p.pair xy (h.flags.dims sy).1 r q
  have rot : ∀ i j k : Fin 3, Ak 2 i j k → Ak 2 j k i := by unfold Ak; decide
  rcases status hx with ⟨sx,p⟩|⟨mx,p⟩
  case inr => exact mark mx p hy hz (.inl e)
  rcases status hy with ⟨sy,q⟩|⟨my,q⟩
  case inr => exact rot _ _ _ (rot _ _ _ (mark my q hz hx (.inr (.inr e))))
  rcases status hz with ⟨sz,r'⟩|⟨mz,r'⟩
  case inr => exact rot _ _ _ (mark mz r' hx hy (.inr (.inl e)))
  rcases h.flags.edges sx sy sz e with ⟨rfl,rfl⟩|g|g
  · exact diagonal p q r'
  · exact Active.project g (h.flags.dims sx).1 (h.flags.dims sy).1 (h.flags.dims sz).1 p q r'
  · have swap : ∀ i j k : Fin 3, Ak 2 i k j → Ak 2 i j k := by unfold Ak; decide
    exact swap _ _ _ (Active.project g (h.flags.dims sx).1 (h.flags.dims sz).1
      (h.flags.dims sy).1 p r' q)

end Shannon.Layer.Active
