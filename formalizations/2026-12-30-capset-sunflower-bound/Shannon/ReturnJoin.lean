module

public import Shannon.ReturnTest
public import Shannon.ReturnWait

@[expose] public section

/-!
# Charging both cuts at the same activation rows
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


open Chain
open Chain.Twin
variable {P Q : Test E} {a b r : Form E} {x : β → Prop} {f : β → E} {l D : ℝ}

lemma TestBound.plain (H : TestBound k j V P Q g l) (h : System j G L s)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i) (hn : 1 < n) :
    g * (∑ i ∈ s, w i) ≤ 𝔼 A : Draw E n, cost V G w (keep L s (P (read A))) := by
  have u : Marked j G L s ∅ := ⟨h,by simp,by simp,by simp⟩
  have v : Pack j G L s ∅ ∅ (fun _ => True) (fun _ => 0) 0 :=
    ⟨u,(p k rfl).1,by simp,by simp,by simp,by simp,by simp⟩
  have c (y : β → Prop) : Charts k G L s y :=
    ⟨p.sub (Finset.filter_subset _ _),p.sub (Finset.filter_subset _ _)⟩
  simpa only [stage,net,Finset.sum_empty,mul_zero,add_zero,sub_zero,keep,
    Finset.filter_empty,Finset.union_empty] using H.value v (c _) hw hn

lemma TestBound.wait (H : TestBound k j V P Q g l) (h : System (j+1) G L s)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i) (hn : 1 < n) :
    (1-dyad (j+1))*g * (∑ i ∈ s, w i) ≤
      𝔼 A : Draw E n, cost V G w (keep L s (P (read A))) := by
  have e := mass_mean w L s front (p := 1-dyad (j+1)) (fun _ hi => prob_hit (h.dims hi).2.1)
  rw [mul_comm _ g,mul_assoc,← e,Finset.mul_expect]
  refine le_trans ?_ (Fintype.expect_const (ι := Form E) _).le
  refine mean_le fun a => (H.plain (h.after_cut a (subset L s (front a))
    (fun _ hi => (kept.mp hi).2)) (p.front h a (subset _ _ _) (fun _ hi => (kept.mp hi).2)) hw hn).trans ?_
  refine mean_le fun A => cost_mono _ _ _ ?_
  intro i hi
  obtain ⟨hi,pi⟩ := kept.mp hi
  exact kept.mpr ⟨(kept.mp hi).1,H.mono pi inf_le_left⟩

def trial (V : Global cap) (G : Model β) (w : β → ℝ) (L : β → Flag E)
    (s m : Finset β) (P Q : Test E) (A : Rows E) :=
  cost V G w (keep L s (late P A) ∪ keep L m (late Q A))

lemma TestBound.join (H : TestBound k j V P Q g l)
    (mono : ∀ ⦃A X Y⦄, Q A X → X.1 ≤ Y.1 → Q A Y) (h : Marked (j+1) G L s m)
    (hm : ∀ i ∈ m, (L i).2 = (L i).1)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i) (a r : Form E) (A : Rows E) :
    cost V G w (keep L (keep L s (pending a r)) (P A)) +
      stage V G w (after a r L) (keep L s (joins a r)) (keep L m (ready a r))
        (keep L s (Fresh a r)) P Q A +
        rate V * (∑ i ∈ keep (after a r L) (keep L m (ready a r)) (Q A), w i) ≤
      trial V G w L s m P Q (prepend a A) := by
  have hg := (p k rfl).1
  let B := keep L s (pending a r)
  let C := keep L s (joins a r)
  let T := keep L s (Fresh a r)
  let M := keep L m (ready a r)
  let F := after a r L
  let D := keep F C (P A) ∪ keep F T (extra P A) ∪ keep F M (Q A)
  have sub : D ⊆ C ∪ M ∪ T := by
    unfold D
    rw [Finset.union_right_comm]
    exact Finset.union_subset_union (Finset.union_subset_union (subset _ _ _) (subset _ _ _)) (subset _ _ _)
  have e : keep F M (Q A) ⊆ keep L m (late Q (prepend a A)) := by
    intro i hi
    obtain ⟨mi,u⟩ := kept.mp hi
    obtain ⟨mi,v⟩ := kept.mp mi
    refine kept.mpr ⟨mi,mono (A := A) (Y := cut a (L i)) u ?_⟩
    by_cases f : front a (L i)
    · rw [show F i = cut a (L i) from full r f]
    rw [show F i = cut r (L i) from backup r f (hm i mi)]
    exact inf_le_left.trans (le_inf le_rfl (miss f))
  have subset₁ : keep L B (P A) ⊆ keep L s (late P (prepend a A)) := by
    intro i hi
    obtain ⟨hi,q⟩ := kept.mp hi
    obtain ⟨si,y⟩ := kept.mp hi
    exact kept.mpr ⟨si,H.mono (Y := cut a (L i)) q (le_inf le_rfl (miss y.1))⟩
  have subset₂ : keep F C (P A) ∪ keep F T (extra P A) ⊆ keep L s (late P (prepend a A)) := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · obtain ⟨hi,q⟩ := kept.mp hi
      obtain ⟨si,y⟩ := kept.mp hi
      have u := (h.flags.dims si).1
      refine kept.mpr ⟨si,H.mono (Y := cut a (L i)) q ?_⟩
      rcases y with y|y
      · rw [show F i = cut a (L i) from full r y]
      rw [show F i = cut r (L i) from blank r u y.1]
      exact inf_le_left.trans (le_inf le_rfl (miss y.1))
    obtain ⟨hi,q⟩ := kept.mp hi
    obtain ⟨si,y⟩ := kept.mp hi
    unfold extra at q
    rw [show F i = L i from y.out] at q
    exact kept.mpr ⟨si,H.mono (Y := cut a (L i)) q (le_inf (h.flags.dims si).1 (miss y.1))⟩
  have v := isolated h hg a r
  unfold stage trial net
  rw [add_assoc,sub_add_cancel]
  refine sum_cost V hw (subset₁.trans Finset.subset_union_left)
    (Finset.union_subset_union subset₂ e) hg ?_ ?_
  · intro i j k hi hj hk z
    exact v (kept.mp hj).1 (sub hk) (Finset.mem_union_left _ (kept.mp hi).1) (hg.rot z)
  · intro i j k hi hj hk z
    exact v (kept.mp hk).1 (sub hi) (Finset.mem_union_right _ (sub hj)) (hg.rot (hg.rot z))

end Shannon.Layer.Active.Return
