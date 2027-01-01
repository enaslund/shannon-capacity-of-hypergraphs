module

public import Shannon.LayerQuotient
public import Shannon.Flags

@[expose] public section

/-!
# Separating words by residue and rank

First group the words by their sum modulo three. These sums form a
ternary quotient. Within a residue we use a binary quotient whose
letters distinguish words with one 2 from words with no 2.
A weak triple of the former kind has a common number of ones.
This lets us apply the estimate for each rank separately.
-/

noncomputable section

namespace Shannon.Layer

open Tensor Target Flags
open scoped Classical Fin.CommRing

abbrev Word (ι : Type) := ι → Fin 3

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def words (ι : Type) : Model (Word ι) :=
  ⟨fun x y z => ∀ t, C3 (x t) (y t) (z t), fun _ _ => C3_diag _⟩

def res (x : Word ι) := ∑ t, x t

def binary (x : Word ι) : Prop := ∀ t, x t ≠ 2

def single (x : Word ι) : Prop := ∃ i, ∀ t, x t = 2 ↔ t = i

def byRes (p : Word ι → Prop) (a : Fin 3) : Finset (Word ι) :=
  (Finset.univ.filter p).filter fun x => res x = a

def role (b : Fin 2) (x : Word ι) : Prop := if b = 0 then single x else binary x

lemma no_two (a b c : Fin 3) (h : C3 a b c) (ha : a ≠ 2) (hb : b ≠ 2)
    (hc : c ≠ 2) : a = b :=
  (show ∀ a b c : Fin 3, C3 a b c → a ≠ 2 → b ≠ 2 → c ≠ 2 → a = b by
    unfold C3; decide) _ _ _ h ha hb hc

variable {x y z : Word ι}

omit [Fintype ι] [DecidableEq ι] in
lemma rot (h : (words ι).H x y z) : (words ι).H y z x :=
  fun t => (show ∀ a b c : Fin 3, C3 a b c → C3 b c a by unfold C3; decide) _ _ _ (h t)

omit [Fintype ι] [DecidableEq ι] in
lemma swap (h : (words ι).H x y z) : (words ι).H y x z :=
  fun t => (show ∀ a b c : Fin 3, C3 a b c → C3 b a c by unfold C3; decide) _ _ _ (h t)

omit [DecidableEq ι] in
theorem residue_line (h : (words ι).H x y z) : C3 (res x) (res y) (res z) := by
  unfold C3 res
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun t _ => h t

omit [DecidableEq ι] in
/-- Only the coordinates where two words may differ contribute to the
difference of their residues. -/
lemma res_sub (s : Finset ι) (h : ∀ i ∉ s, x i = y i) :
    res x - res y = (∑ i ∈ s, x i) - ∑ i ∈ s, y i := by
  rw [res, res, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => sub_eq_zero.mpr (h i hi)).symm

omit [DecidableEq ι] in
lemma res_eq_on (s : Finset ι) (e : res x = res y) (h : ∀ i ∉ s, x i = y i) :
    ∑ i ∈ s, x i = ∑ i ∈ s, y i :=
  sub_eq_zero.mp ((res_sub s h).symm.trans (sub_eq_zero.mpr e))

omit [DecidableEq ι] in
lemma no_mixed (hx : binary x) (hy : binary y) (hz : single z)
    (h : (words ι).H x y z) (e : res x = res y) : False := by
  obtain ⟨i, hi⟩ := hz
  have eq : x i = y i := by
    simpa using res_eq_on {i} e (fun j hj =>
      no_two _ _ _ (h j) (hx j) (hy j) ((hi j).not.mpr (by simpa using hj)))
  have hi' := (show ∀ a b c : Fin 3, C3 a b c → a = b → c = 2 → a = 2 by
    unfold C3; decide) _ _ _ (h i) eq ((hi _).mpr rfl)
  exact hx i hi'

omit [DecidableEq ι] in
private lemma role_line {i j k : Fin 2} (hx : role i x) (hy : role j y) (hz : role k z)
    (h : (words ι).H x y z) (e : res x = res y) (e' : res y = res z) : S2 i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try (unfold S2; decide)
  · exact (no_mixed hy hz hx (rot h) e').elim
  · exact (no_mixed hz hx hy (rot (rot h)) (e.trans e').symm).elim
  · exact (no_mixed hx hy hz h e).elim

lemma rank_residue (hx : single x) : res x = ((ones x).card : Fin 3) + 2 := by
  obtain ⟨i, hi⟩ := hx
  have e (t) : x t = (if x t = 1 then 1 else 0) + (if t = i then 2 else 0) := by
    simp only [←hi]
    exact (show ∀ v : Fin 3, v = (if v = 1 then 1 else 0) + (if v = 2 then 2 else 0)
      by decide) _
  unfold res ones
  rw [← Finset.sum_boole]
  conv_lhs => arg 2; ext t; rw [e t]
  rw [Finset.sum_add_distrib]
  simp

private lemma rank_close (hy : single y) (hz : single z)
    (h : (words ι).H x y z) : (ones x).card ≤ (ones y).card + 2 := by
  obtain ⟨j, hj⟩ := hy
  obtain ⟨k, hk⟩ := hz
  have sub : ones x ⊆ insert j (insert k (ones y)) := by
    intro t ht
    simp only [Finset.mem_insert]
    by_cases e : t = j
    · exact Or.inl e
    by_cases e' : t = k
    · exact Or.inr (Or.inl e')
    have hx' := (Finset.mem_filter.mp ht).2
    have eq := no_two _ _ _ (h t) (by rw [hx']; decide) ((hj t).not.mpr e) ((hk t).not.mpr e')
    exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq.symm.trans hx'⟩))
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_insert_le _ _) _))

lemma ranks_equal (hx : single x) (hy : single y) (hz : single z)
    (h : (words ι).H x y z) (e : res x = res y) : (ones x).card = (ones y).card := by
  rw [rank_residue hx, rank_residue hy] at e
  have he := congrArg Fin.val (add_right_cancel e)
  rw [Fin.val_natCast, Fin.val_natCast] at he
  have le := rank_close hy hz h
  have ge := rank_close hx hz (swap h)
  omega

variable (V : Global cap)
    (w : Word ι → ℝ) (hw : ∀ x, 0 ≤ w x)

include hw in
private lemma binary_value (a : Fin 3) :
    ∑ x ∈ byRes binary a, w x ≤ cost V (words ι) w (byRes binary a) := by
  let s : Finset (Word ι) := byRes binary a
  let v (i : s) := w i.val
  let t (i : s) : Finset (Word ι) := {i.val}
  have elem (i : s) : binary i.val :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp i.property).1).2
  rw [← Finset.sum_coe_sort, ← independent_price V v (fun i => hw i.val)]
  apply quotient V _ _ _ s t _ hw
  · exact fun i => Finset.singleton_subset_iff.mpr i.property
  · intro i j k x y z hx hy hz h
    simp only [t, Finset.mem_singleton] at hx hy hz
    subst x y z
    exact ⟨Subtype.ext (funext fun r => no_two _ _ _ (h r) (elem i r) (elem j r) (elem k r)),
      Subtype.ext (funext fun r => no_two _ _ _ (rot h r) (elem j r) (elem k r) (elem i r))⟩
  · exact fun i => (block (words ι) (t i)).lower V (fun x => w x.val) ⟨i.val, by simp [t]⟩

/-- A uniform estimate on the equal-rank systems, independent of how
it was obtained. This lets a different rank calculation feed the same
residue and product arguments. -/
def RankBound {T : Graph} (V : Global T) (η : ℝ) : Prop :=
  ∀ ⦃ι β : Type⦄ [Fintype ι] [DecidableEq ι] [Fintype β]
    (G : Model β) (w : β → ℝ), (∀ i, 0 ≤ w i) →
    ∀ (x : β → ι → Fin 3) (a : β → ι) (r : ℕ), Function.Injective x →
      (∀ b i, x b i = 2 ↔ i = a b) → (∀ b, (ones (x b)).card = r) →
      (∀ i j k, G.H i j k → ∀ t, C3 (x i t) (x j t) (x k t)) →
      η * (∑ i, w i) ≤ G.price V w

variable {η : ℝ} (hη : 0 ≤ η) (R : RankBound V η)

/-- Within one residue class, group the words by the number of ones.
This works for any injective encoding that preserves weak triples on
the class, including the four-letter encoding in `ReturnWord`. -/
lemma RankBound.residue {β : Type} {V : Global cap} (R : RankBound V η) (hη : 0 ≤ η)
    (G : Model β) (w : β → ℝ) (hw : ∀ x, 0 ≤ w x) (s : Finset β)
    (f : β → Word ι) (hf : Function.Injective f) (a : Fin 3)
    (member : ∀ x ∈ s, single (f x) ∧ res (f x) = a)
    (line : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, G.H x y z → (words ι).H (f x) (f y) (f z)) :
    η * ∑ x ∈ s, w x ≤ cost V G w s := by
  let r (x : β) : Fin (Fintype.card ι + 1) :=
    ⟨(ones (f x)).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  let t j := s.filter (fun x => r x = j)
  let v j := η * ∑ x ∈ t j, w x
  have mem {i x} (h : x ∈ t i) : x ∈ s := (Finset.mem_filter.mp h).1
  have e : ∑ j, v j = η * ∑ x ∈ s, w x := by
    unfold v t
    rw [← Finset.mul_sum, Finset.sum_fiberwise]
  rw [← e, ← independent_price V v (fun _ => mul_nonneg hη (Finset.sum_nonneg fun x _ => hw _))]
  apply quotient V _ _ _ s t _ hw (fun _ => Finset.filter_subset _ _)
  · intro i j k x y z hx hy hz h
    obtain ⟨px, ex⟩ := member x (mem hx)
    obtain ⟨py, ey⟩ := member y (mem hy)
    obtain ⟨pz, ez⟩ := member z (mem hz)
    have H := line x (mem hx) y (mem hy) z (mem hz) h
    rw [← (Finset.mem_filter.mp hx).2, ← (Finset.mem_filter.mp hy).2, ← (Finset.mem_filter.mp hz).2]
    exact ⟨Fin.ext (ranks_equal px py pz H (ex.trans ey.symm)),
      Fin.ext (ranks_equal py pz px (rot H) (ey.trans ez.symm))⟩
  · intro i
    choose p hp using fun x : t i => (member x (mem x.property)).1
    unfold v
    rw [← Finset.sum_coe_sort]
    exact R (block G (t i)) _ (fun x => hw x.val) (fun x => f x.val) p i.val
      (hf.comp Subtype.val_injective) hp
      (fun x => congrArg Fin.val (Finset.mem_filter.mp x.property).2)
      (fun x y z => line x (mem x.property) y (mem y.property) z (mem z.property))

include hη R hw in
private theorem inside (a : Fin 3) :
    S V (η * ∑ x ∈ byRes single a, w x) (∑ x ∈ byRes binary a, w x) ≤
    cost V (words ι) w (Finset.univ.filter fun x => res x = a) := by
  apply quotient V _ _ ordered _ (fun b => byRes (role b) a) _ hw
  · intro b x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  · intro i j k x y z hx hy hz h
    simp only [byRes, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz
    exact role_line hx.1 hy.1 hz.1 h (hx.2.trans hy.2.symm) (hy.2.trans hz.2.symm)
  · intro b
    fin_cases b
    · apply R.residue hη (words ι) w hw (byRes single a) id Function.injective_id a
      · simp [byRes]
      · exact fun _ _ _ _ _ _ h => h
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
  rw [← (Finset.mem_filter.mp hx).2, ← (Finset.mem_filter.mp hy).2, ← (Finset.mem_filter.mp hz).2]
  exact residue_line h

end Shannon.Layer
