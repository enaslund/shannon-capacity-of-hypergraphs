module

public import CompleteGraph.Weighted

@[expose] public section

/-!
# Uniform three-petal sunflowers and the critical weight

A transversal encodes a word over an arbitrary complete alphabet. For the
converse, use a uniform family as a weighted binary code and extend the
alphabet one letter at a time. All finite statements and the equivalence
of upper bounds are unconditional.
-/

noncomputable section
namespace Shannon.Complete
open Tensor Target Set

variable {ι : Type} {n d r : ℕ}

/-- A common exponential upper bound on all nonempty uniform levels
on arbitrary finite ground sets. -/
def UniformBound (b : ℝ) : Prop :=
  ∀ {d r : ℕ}, 0 < r → ∀ {ι : Type} [Fintype ι] (A : ι → Set (Fin d)),
    SunflowerFree A → (∀ i, (A i).ncard = r) → (Fintype.card ι : ℝ) ≤ b ^ r

/-- Incidence vector of one letter. -/
def unitWord (a : Fin n) (j : Fin n) : Fin 2 := if j = a then 1 else 0

theorem unit_projects (x y z : Fin n)
    (h : ∀ j, S2 (unitWord x j) (unitWord y j) (unitWord z j)) : K n x y z := by
  by_cases xy : x = y
  · subst y
    by_cases xz : x = z
    · exact Or.inl ⟨rfl,xz⟩
    · simpa [unitWord, xz, S2] using h x
  by_cases yz : y = z
  · subst z
    simpa [unitWord, Ne.symm xy, S2] using h y
  by_cases zx : z = x
  · subst z
    simpa [unitWord, xy, S2] using h x
  exact Or.inr ⟨xy,yz,zx⟩

/-- The set of position-symbol pairs is uniform and sunflower-free. -/
theorem transversal {w : ι → Fin d → Fin n} (hw : IsCode (K n) w) :
    ∃ A : ι → Set (Fin (Fintype.card (Fin d × Fin n))),
      SunflowerFree A ∧ ∀ i, (A i).ncard = d := by
  let e := Fintype.equivFin (Fin d × Fin n)
  let v (i : ι) (j : Fin (Fintype.card (Fin d × Fin n))) :=
    unitWord (w i (e.symm j).1) (e.symm j).2
  have hv : IsCode S2 v := by
    intro x y z h
    apply hw
    intro j
    apply unit_projects
    intro a
    simpa only [v,Equiv.symm_apply_apply] using h (e (j,a))
  refine ⟨_,hv.sunflowerFree,fun i => ?_⟩
  have he : ones (v i) = Set.range (fun j => e (j,w i j)) := by
    ext x
    obtain ⟨⟨j,a⟩,rfl⟩ := e.surjective x
    simp [ones,v,unitWord,eq_comm (a := a)]
  rw [he, Set.ncard_range_of_injective]
  · simp
  · exact fun a b h => congrArg Prod.fst (e.injective h)

theorem UniformBound.le {b : ℝ} (hb : UniformBound b) (hb₀ : 0 ≤ b)
    (n : ℕ) [NeZero n] : k n ≤ b := by
  apply capacity_le hb₀
  intro d hd ι f w hw
  obtain ⟨A,hA,hr⟩ := transversal hw
  exact hb hd A hA hr

def incidence (A : Set (Fin d)) (j : Fin d) : Fin 2 := by
  classical
  exact if j ∈ A then 1 else 0

theorem uniform_code {A : ι → Set (Fin d)} (hA : SunflowerFree A)
    (hu : ∀ i, (A i).ncard = r) : IsCode S2 (fun i => incidence (A i)) := by
  classical
  have read (i) : ones (incidence (A i)) = A i := by ext; simp [ones,incidence]
  rw [sunflower_iff]
  simp only [read]
  exact ⟨fun i j hij => hA.1 (Set.eq_of_subset_of_ncard_le hij (by rw [hu,hu])),hA.2⟩

theorem incidence_mass (a : ℝ) (ha : 0 ≤ a) (A : Set (Fin d)) :
    ∏ j, ((Binary.sun a).val.mass (incidence A j) : ℝ) = a ^ (d - A.ncard) := by
  classical
  have he (j : Fin d) : ((Binary.sun a).val.mass (incidence A j) : ℝ) =
      if j ∈ A then 1 else a := by
    by_cases hj : j ∈ A <;> simp [Binary.sun, Weighted.sun, incidence, hj, max_eq_left ha]
  have hc : (Finset.univ.filter (fun j => j ∉ A)).card = d - A.ncard := by
    have hd : (Aᶜ).ncard = d - A.ncard := by simpa using Set.ncard_compl A
    rw [← hd, Set.ncard_eq_toFinset_card]
    congr 1
    ext
    simp
  simp_rw [he]
  rw [Finset.prod_ite]
  simp [hc]

/-- A uniform family gives a finite lower bound, for every binary weight. -/
theorem uniform_weight [Fintype ι] {A : ι → Set (Fin d)} (hA : SunflowerFree A)
    (hu : ∀ i, (A i).ncard = r) (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) :
    (Fintype.card ι : ℝ) * a ^ (d-r) ≤ F a ^ d := by
  have h := (global_exists (Binary.sun a)).some.code_bound (Binary.sun a) hd _
    (uniform_code hA hu)
  simp_rw [incidence_mass a ha,hu] at h
  simpa [F,theta] using h

/-- In particular the recurrence iterates without any loss of constants. -/
theorem family_step [Fintype ι] {A : ι → Set (Fin d)} (hA : SunflowerFree A)
    (hu : ∀ i, (A i).ncard = r) (hd : 0 < d) (n : ℕ) [NeZero n] :
    (Fintype.card ι : ℝ) * k n ^ (d-r) ≤ k (n+1) ^ d :=
  (uniform_weight hA hu hd (k_pos n).le).trans
    (pow_le_pow_left₀ (zero_le_one.trans (one_le_F _)) (F_step n) d)

theorem uniform_of_fixed {b : ℝ} (h : F b = b) : UniformBound b := by
  have hb := zero_lt_one.trans_le ((one_le_F b).trans_eq h)
  intro d r hr ι f A hA hu
  rcases isEmpty_or_nonempty ι with he | hi
  · simp [Fintype.card_eq_zero, (pow_pos hb r).le]
  obtain ⟨i⟩ := hi
  have hrd : r ≤ d := by simpa [hu] using (A i).ncard_le_card
  have hw := uniform_weight hA hu (hr.trans_le hrd) hb.le
  rw [h, show b^d = b^r * b^(d-r) by rw [← pow_add, Nat.add_sub_of_le hrd]] at hw
  exact le_of_mul_le_mul_right hw (pow_pos hb _)

/-- A positive excess at an upper bound would force at least that
much growth at every step. This applies to both alphabet sequences. -/
theorem fixed_of_iteration {u : ℕ → ℝ} {b : ℝ}
    (one : ∀ n : ℕ, [NeZero n] → 1 ≤ u n)
    (step : ∀ n : ℕ, [NeZero n] → F (u n) ≤ u (n+1))
    (h : ∀ n : ℕ, [NeZero n] → u n ≤ b) : F b = b := by
  refine le_antisymm (le_of_not_gt fun hg => ?_) (le_F _)
  obtain ⟨m,hm⟩ := exists_nat_gt ((b-1)/(F b-b))
  have aux (i : ℕ) : 1 + (i:ℝ) * (F b-b) ≤ u (i+1) := by
    induction i with
    | zero => simpa using one 1
    | succ i ih =>
      have hi := F_incr (zero_le_one.trans (one (i+1))) (h _)
      push_cast
      linarith [step (i+1)]
  linarith [(div_lt_iff₀ (sub_pos.mpr hg)).mp hm,aux m,h (m+1)]

theorem fixed_of_k_le {b : ℝ} (h : ∀ n : ℕ, [NeZero n] → k n ≤ b) : F b = b :=
  fixed_of_iteration one_le_k F_step h

theorem fixed_iff {b : ℝ} (hb : 0 ≤ b) : F b = b ↔ UniformBound b :=
  ⟨uniform_of_fixed, fun h => fixed_of_k_le fun n _ => h.le hb n⟩

theorem uniform_iff {b : ℝ} (hb : 0 ≤ b) :
    UniformBound b ↔ ∀ n : ℕ, [NeZero n] → k n ≤ b :=
  ⟨fun h n _ => h.le hb n, fun h => uniform_of_fixed (fixed_of_k_le h)⟩

end Shannon.Complete
