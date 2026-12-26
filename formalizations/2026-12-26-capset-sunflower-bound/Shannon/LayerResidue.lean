module

public import Shannon.LayerRank

@[expose] public section

/-! The residue and rank partitions of the one-exception layer. -/

noncomputable section

namespace Shannon.Layer

open Tensor Target Flags
open scoped Classical Fin.CommRing

abbrev Word (ι : Type) := ι → Fin 3

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def words (ι : Type) : Model (Word ι) :=
  ⟨fun x y z => ∀ t, C3 (x t) (y t) (z t),fun _ _ => C3_diag _⟩

def res (x : Word ι) := ∑ t, x t

def binary (x : Word ι) : Prop := ∀ t, x t ≠ 2

def single (x : Word ι) : Prop := ∃ i, ∀ t, x t = 2 ↔ t = i

def byRes (p : Word ι → Prop) (a : Fin 3) : Finset (Word ι) :=
  (Finset.univ.filter p).filter fun x => res x = a

def role (b : Fin 2) (x : Word ι) : Prop := if b = 0 then single x else binary x

private lemma no_two (a b c : Fin 3) (h : C3 a b c) (ha : a ≠ 2) (hb : b ≠ 2)
    (hc : c ≠ 2) : a = b :=
  (show ∀ a b c : Fin 3, C3 a b c → a ≠ 2 → b ≠ 2 → c ≠ 2 → a = b by
    unfold C3; decide) _ _ _ h ha hb hc

variable {x y z : Word ι}

omit [Fintype ι] [DecidableEq ι] in
private lemma rot (h : (words ι).H x y z) : (words ι).H y z x :=
  fun t => (show ∀ a b c : Fin 3, C3 a b c → C3 b c a by unfold C3; decide) _ _ _ (h t)

omit [Fintype ι] [DecidableEq ι] in
private lemma swap (h : (words ι).H x y z) : (words ι).H y x z :=
  fun t => (show ∀ a b c : Fin 3, C3 a b c → C3 b a c by unfold C3; decide) _ _ _ (h t)

omit [DecidableEq ι] in
theorem residue_line (h : (words ι).H x y z) : C3 (res x) (res y) (res z) := by
  unfold C3 res
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun t _ => h t

private lemma no_mixed (hx : binary x) (hy : binary y) (hz : single z)
    (h : (words ι).H x y z) (e : res x = res y) : False := by
  obtain ⟨i,hi⟩ := hz
  have hs : ∑ j ∈ Finset.univ.erase i, x j = ∑ j ∈ Finset.univ.erase i, y j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    exact no_two _ _ _ (h j) (hx j) (hy j) ((hi j).not.mpr (Finset.mem_erase.mp hj).1)
  rw [res,res,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ y (Finset.mem_univ i),hs] at e
  have eq := add_right_cancel e
  have hi' := (show ∀ a b c : Fin 3, C3 a b c → a = b → c = 2 → a = 2 by
    unfold C3; decide) _ _ _ (h i) eq ((hi _).mpr rfl)
  exact hx i hi'

private lemma role_line {i j k : Fin 2} (hx : role i x) (hy : role j y) (hz : role k z)
    (h : (words ι).H x y z) (e : res x = res y) (e' : res y = res z) : S2 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try (unfold S2; decide)
  · exact (no_mixed hy hz hx (rot h) e').elim
  · exact (no_mixed hz hx hy (rot (rot h)) (e.trans e').symm).elim
  · exact (no_mixed hx hy hz h e).elim

private lemma rank_residue (hx : single x) : res x = ((ones x).card : Fin 3) + 2 := by
  obtain ⟨i,hi⟩ := hx
  have e (t) : x t = (if x t = 1 then 1 else 0) + (if t = i then 2 else 0) := by
    simp only [←hi]
    exact (show ∀ v : Fin 3, v = (if v = 1 then 1 else 0) + (if v = 2 then 2 else 0)
      by decide) _
  unfold res ones
  rw [← Finset.sum_boole]
  conv_lhs => arg 2; ext t; rw [e t]
  rw [Finset.sum_add_distrib]
  simp

private lemma rank_close (_hx : single x) (hy : single y) (hz : single z)
    (h : (words ι).H x y z) : (ones x).card ≤ (ones y).card + 2 := by
  obtain ⟨j,hj⟩ := hy
  obtain ⟨k,hk⟩ := hz
  have sub : ones x ⊆ insert j (insert k (ones y)) := by
    intro t ht
    simp only [Finset.mem_insert]
    by_cases e : t = j
    · exact Or.inl e
    by_cases e' : t = k
    · exact Or.inr (Or.inl e')
    have hx' := (Finset.mem_filter.mp ht).2
    have eq := no_two _ _ _ (h t) (by rw [hx']; decide) ((hj t).not.mpr e) ((hk t).not.mpr e')
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm.trans hx'⟩))
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_insert_le _ _) _))

private lemma ranks_equal (hx : single x) (hy : single y) (hz : single z)
    (h : (words ι).H x y z) (e : res x = res y) : (ones x).card = (ones y).card := by
  rw [rank_residue hx,rank_residue hy] at e
  have he := congrArg Fin.val (add_right_cancel e)
  rw [Fin.val_natCast,Fin.val_natCast] at he
  have le := rank_close hx hy hz h
  have ge := rank_close hy hx hz (swap h)
  omega

variable (V : Global cap) {g : ℝ} (hg : 0 ≤ g) (H : FlagBound V g)
    (w : Word ι → ℝ) (hw : ∀ x, 0 ≤ w x)

include hw in
private lemma binary_value (a : Fin 3) :
    ∑ x ∈ byRes binary a, w x ≤ cost V (words ι) w (byRes binary a) := by
  let s : Finset (Word ι) := byRes binary a
  let v (i : s) := w i.val
  let t (i : s) : Finset (Word ι) := {i.val}
  have elem (i : s) : binary i.val :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp i.property).1).2
  rw [← Finset.sum_coe_sort,← independent_price V v (fun i => hw i.val)]
  apply quotient V _ _ _ s t _ hw
  · exact fun i => Finset.singleton_subset_iff.mpr i.property
  · intro i j k x y z hx hy hz h
    simp only [t,Finset.mem_singleton] at hx hy hz
    subst x y z
    exact ⟨Subtype.ext (funext fun r => no_two _ _ _ (h r) (elem i r) (elem j r) (elem k r)),
      Subtype.ext (funext fun r => no_two _ _ _ (rot h r) (elem j r) (elem k r) (elem i r))⟩
  · exact fun i => (block (words ι) (t i)).lower V (fun x => w x.val) ⟨i.val,by simp [t]⟩

/-- A uniform estimate on the equal-rank systems, independent of how
it was obtained. This lets a different rank calculation feed the same
residue and product arguments. -/
def RankBound (V : Global cap) (η : ℝ) : Prop :=
  ∀ ⦃ι β : Type⦄ [Fintype ι] [DecidableEq ι] [Fintype β]
    (G : Model β) (w : β → ℝ), (∀ i, 0 ≤ w i) →
    ∀ (x : β → ι → Fin 3) (a : β → ι) (r : ℕ), Function.Injective x →
      (∀ b i, x b i = 2 ↔ i = a b) → (∀ b, (ones (x b)).card = r) →
      (∀ i j k, G.H i j k → ∀ t, C3 (x i t) (x j t) (x k t)) →
      η * (∑ i, w i) ≤ G.price V w

variable {η : ℝ} (hη : 0 ≤ η) (R : RankBound V η)

include hη R hw in
private lemma single_value (a : Fin 3) :
    (η) * ∑ x ∈ byRes single a, w x ≤ cost V (words ι) w (byRes single a) := by
  let s : Finset (Word ι) := byRes single a
  let r (x : Word ι) : Fin (Fintype.card ι + 1) :=
    ⟨(ones x).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  let t j := s.filter (fun x => r x = j)
  let v j := (η) * ∑ x ∈ t j, w x
  have elem {i x} (h : x ∈ t i) : single x ∧ res x = a ∧ r x = i := by
    simp only [t,s,byRes,Finset.mem_filter,Finset.mem_univ,true_and] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  have e : ∑ j, v j = (η) * ∑ x ∈ s, w x := by
    unfold v t
    rw [← Finset.mul_sum,Finset.sum_fiberwise]
  rw [← e,← independent_price V v (fun j => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun x _ => hw _))]
  apply quotient V _ _ _ s t _ hw (fun _ => Finset.filter_subset _ _)
  · intro i j k x y z hx hy hz h
    obtain ⟨px,ex,rfl⟩ := elem hx
    obtain ⟨py,ey,rfl⟩ := elem hy
    obtain ⟨pz,ez,rfl⟩ := elem hz
    exact ⟨Fin.ext (ranks_equal px py pz h (ex.trans ey.symm)),
      Fin.ext (ranks_equal py pz px (rot h) (ey.trans ez.symm))⟩
  · intro i
    have one (x : t i) := (elem x.property).1
    choose p hp using one
    unfold v
    rw [← Finset.sum_coe_sort]
    exact R (block (words ι) (t i)) _ (fun x => hw x.val)
      Subtype.val p i.val Subtype.val_injective hp
      (fun x => congrArg Fin.val (elem x.property).2.2) (fun _ _ _ h => h)

include hη R hw in
private theorem inside (a : Fin 3) :
    S V (η * ∑ x ∈ byRes single a, w x) (∑ x ∈ byRes binary a, w x) ≤
    cost V (words ι) w (Finset.univ.filter fun x => res x = a) := by
  apply quotient V _ _ ordered _ (fun b => byRes (role b) a) _ hw
  · intro b x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
  · intro i j k x y z hx hy hz h
    simp only [byRes,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy hz
    exact role_line hx.1 hy.1 hz.1 h (hx.2.trans hy.2.symm) (hy.2.trans hz.2.symm)
  · intro b
    fin_cases b
    · exact single_value V w hw hη R a
    · exact binary_value V w hw a

include hη R hw in
/-- In each residue, the exceptional layer has the doubled role. -/
theorem by_residues_of_rank :
    ternary.price V (fun a => S V (η * ∑ x ∈ byRes single a, w x)
      (∑ x ∈ byRes binary a, w x)) ≤ (words ι).price V w := by
  rw [← cost_univ V (words ι) w]
  apply quotient V _ _ ternary _ (fun a => Finset.univ.filter fun x => res x = a) _
    hw (fun _ => Finset.subset_univ _) _ (inside V w hw hη R)
  intro i j k x y z hx hy hz h
  rw [← (Finset.mem_filter.mp hx).2,← (Finset.mem_filter.mp hy).2,← (Finset.mem_filter.mp hz).2]
  exact residue_line h

include hg H hw in
/-- In each residue, the exceptional layer has the doubled role. -/
theorem by_residues :
    ternary.price V (fun a => S V (7*g/8 * ∑ x ∈ byRes single a, w x)
      (∑ x ∈ byRes binary a, w x)) ≤ (words ι).price V w :=
  by_residues_of_rank V w hw (η := 7*g/8) (by positivity)
    (by intro ι β _ _ _ G w hw; exact rank_bound V hg H G w hw)

end Shannon.Layer
