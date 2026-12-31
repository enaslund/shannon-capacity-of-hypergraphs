module

public import Shannon.UpperLayers
public import Shannon.ProjectiveBasis
public import Shannon.Layer

@[expose] public section

/-!
# Two binary rows for an attached layer of rank one

In a full image the nonzero lower vector has three possible colors.
A proper triple of full images takes all three colors. The other
images we keep have equal upper and lower images. Two of those
cannot form a triple with one full image.
-/

noncomputable section
namespace Shannon.Layer.Active.Projection
open Tensor Target Flags Axial Projective
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E β : Type} [AddCommGroup E] [Module F E] [Finite E] {G : Model β}
  {L : β → Flag E} {s t : Finset β} {w : β → ℝ} {V : Global cap}
  {X Y Z : Flag E} {u v z : Label E} {a b : Form E}

abbrev Bits := F × F

def flat (x : Label Bits) : Prop := x.2 = 0 ∨ x.2 = x.1
def color (x : Bits) : Fin 3 := if x.1 = 0 then 0 else if x.2 = 0 then 1 else 2

lemma blocked {x y z : Label Bits} (hx : distinct x) (hy : flat y) (hz : flat z) :
    ¬link x y z := by
  have follow {p : Label Bits} {q : Bits} (h : flat p) (e : follows p q) :
      q = 0 ∨ q = p.1 := by
    rcases h with h|h <;> rcases e with rfl|rfl <;> simp [h,double]
  have cyc {p q : Label Bits} (u : flat p) (v : flat q) (e : cycle x p q) : False := by
    have e₁ := (follow v e.2.2).resolve_left hx.1
    have e₂ := (follow u e.2.1).resolve_left (e₁ ▸ hx.1)
    have h : x.1 = p.1 := e₁.trans e₂
    rcases e.1 with r|r
    · exact hx.2.2 (h.trans r).symm
    exact hx.2.1 (add_left_cancel ((h.trans r).symm.trans (add_zero _).symm))
  rintro (⟨e,f,g⟩|c|c)
  · rcases hy with y'|y' <;> rcases hz with z'|z' <;>
      simp only [y',z',← e,← f,add_zero,add_assoc,double] at g
    all_goals rcases g with g|g
    all_goals first | exact hx.2.1 g | exact hx.2.2 g |
      exact hx.2.1 (add_right_cancel (g.trans (zero_add _).symm)) |
      exact hx.2.2 (add_right_cancel (g.trans (double _).symm))
  · exact cyc hy hz c
  exact cyc hz hy c

set_option synthInstance.maxSize 8192 in
lemma rainbow {x y z : Label Bits} (hx : distinct x) (hy : distinct y) (hz : distinct z)
    (e : link x y z) : C3 (color x.1) (color y.1) (color z.1) ∧ color x.1 ≠ color y.1 := by
  have diff {p q : Label Bits} (h : distinct p) (r : follows p q.1) : p.1 ≠ q.1 := by
    intro a
    rcases r with r|r
    · exact h.2.2 (a.trans r).symm
    exact h.2.1 (add_left_cancel ((a.trans r).symm.trans (add_zero _).symm))
  have yes : ∀ i j k : Bits, i ≠ 0 → j ≠ 0 → k ≠ 0 → i ≠ j → j ≠ k → k ≠ i →
      C3 (color i) (color j) (color k) ∧ color i ≠ color j := by
    unfold C3 color
    simp only [Prod.forall, ne_eq, Prod.ext_iff]; decide +kernel
  have no : ∀ i j k l : Bits, i ≠ 0 → j ≠ 0 → j ≠ i → k ≠ 0 → k ≠ i → l ≠ 0 → l ≠ i →
          ¬(j+k+l = 0 ∨ j+k+l = i) := by
    simp only [Prod.forall, ne_eq, Prod.ext_iff]
    decide +kernel
  apply yes _ _ _ hx.1 hy.1 hz.1
  all_goals
    rcases e with ⟨a,b,c⟩|e|e
    · exact (no _ _ _ _ hx.1 hx.2.1 hx.2.2 hy.2.1 (a.symm ▸ hy.2.2)
        hz.2.1 (b.symm ▸ hz.2.2) c).elim
    all_goals
      first | exact diff hx e.1 | exact diff hy e.2.1 | exact diff hz e.2.2 |
        exact Ne.symm (diff hx e.1) | exact Ne.symm (diff hz e.2.1) | exact Ne.symm (diff hy e.2.2)

def both (a b : Form E) (X : Flag E) := hit a X.2 ∧ hit b (cut a X).2

def first (a b : Form E) (X : Flag E) := hit a X.1 ∧ ¬hit b (cut a X).2

def second (a b : Form E) (X : Flag E) := ¬hit a X.2 ∧ hit b X.1

def neither (a b : Form E) (X : Flag E) := ¬hit a X.2 ∧ ¬hit b X.2

def image (a b : Form E) (u : Label E) : Label Bits :=
  Prod.map (a.prod b) (a.prod b) u

lemma members (hu : BasisAt X u) {t : E} (ht : t ∈ X.2) :
    t = 0 ∨ t = u.1 ∨ t = u.2 ∨ t = u.1+u.2 := by
  have e : adjoin X.1 u.2 = X.2 := by
    apply Submodule.eq_of_le_of_finrank_eq (adjoin_le hu.dims.1 hu.member)
    rw [Flags.rank hu.outside,hu.dims.2.1,hu.dims.2.2]
  have l : adjoin ⊥ u.1 = X.1 := by
    apply Submodule.eq_of_le_of_finrank_eq (adjoin_le bot_le hu.here)
    rw [Flags.rank (show u.1 ∉ (⊥ : Space E) from hu.nonzero),finrank_bot,hu.dims.2.1]
  rw [← e,← l] at ht
  rcases cases_mem ht with h|⟨s,p,rfl⟩
  · rcases cases_mem h with b|⟨r,b,rfl⟩
    · exact .inl b
    exact .inr (.inl (by rw [show r=0 from b,zero_add]))
  rcases cases_mem p with b|⟨r,b,rfl⟩
  · simp [show s=0 from b]
  simp [show r=0 from b]

lemma lower (hu : BasisAt X u) (h : hit a X.1) : a u.1 = 1 := by
  have l : adjoin ⊥ u.1 = X.1 := by
    apply Submodule.eq_of_le_of_finrank_eq (adjoin_le bot_le hu.here)
    rw [Flags.rank (show u.1 ∉ (⊥ : Space E) from hu.nonzero),finrank_bot,hu.dims.2.1]
  rw [← l,hit_adjoin (fun k => k bot_le)] at h
  exact h

lemma big (hu : BasisAt X u) (p : both a b X) : distinct (image a b u) := by
  obtain ⟨s,hs,ha⟩ := hit_iff.mp p.1
  obtain ⟨t,ht,hb⟩ := hit_iff.mp p.2
  have ha' : a t = 0 := ht.2
  have test : ∀ x y : Bits, (x.1 = 1 ∨ y.1 = 1 ∨ x.1 + y.1 = 1) →
      (x = (0,1) ∨ y = (0,1) ∨ x+y = (0,1)) → x ≠ 0 ∧ y ≠ 0 ∧ y ≠ x := by
    simp only [Prod.forall, ne_eq, Prod.ext_iff]
    decide +kernel
  apply test (a u.1,b u.1) (a u.2,b u.2)
  · rcases members hu hs with rfl|rfl|rfl|rfl <;> simp_all
  have eq : (a t,b t) = ((0,1) : Bits) := Prod.ext ha' hb
  rcases members hu ht.1 with rfl|rfl|rfl|rfl
  · simp at hb
  · exact .inl eq
  · exact .inr (.inl eq)
  exact .inr (.inr (by simpa using eq))

lemma small (hu : BasisAt X u) (p : first a b X ∨ second a b X ∨ neither a b X) :
    flat (image a b u) := by
  have e := hu.member
  have d := hu.dims.1 hu.here
  change (a u.2,b u.2) = 0 ∨ (a u.2,b u.2) = (a u.1,b u.1)
  rcases p with p|p|p
  · have l := lower hu p.1
    rcases (show ∀ i : F, i = 0 ∨ i = 1 by decide) (a u.2) with m|m
    · have c : b u.2 = 0 := miss p.2 (Submodule.mem_inf.mpr ⟨e,m⟩)
      exact .inl (Prod.ext m c)
    have c : b (u.1+u.2) = 0 :=
      miss p.2 (Submodule.mem_inf.mpr ⟨X.2.add_mem d e,by simp [l,m,double]⟩)
    rw [map_add] at c
    exact .inr (Prod.ext (m.trans l.symm) (add_left_cancel (c.trans (double _).symm)))
  · have l := lower hu p.2
    rcases (show ∀ i : F, i = 0 ∨ i = 1 by decide) (b u.2) with m|m
    · exact .inl (Prod.ext (show a u.2 = 0 from miss p.1 e) m)
    exact .inr (Prod.ext ((show a u.2 = 0 from miss p.1 e).trans (show a u.1 = 0 from miss p.1 d).symm)
      (m.trans l.symm))
  exact .inl (Prod.ext (show a u.2 = 0 from miss p.1 e) (show b u.2 = 0 from miss p.2 e))

end Shannon.Layer.Active.Projection
