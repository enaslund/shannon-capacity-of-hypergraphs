module

public import Shannon.Bank

@[expose] public section

/-!
# Conditional dyadic reduction

Tests may depend on the actual earlier coordinates. We only require
that the readings at position i determine its value after B doublings,
once the physical prefix is fixed. The synchronized digit tests recover
that prefix before the argument advances to the next position.
-/

namespace Shannon
noncomputable section
open MeasureTheory

def DyadicRule {n} (B : ℕ) (E : Set (Torus n)) :=
  ∀ i : Fin n, Staged
    (fun x y z => inside E x y z ∧ ∀ j < i, x j = y j ∧ y j = z j)
    (fun x y _ => (2^B : ℕ) • x i = (2^B : ℕ) • y i)

namespace DyadicRule
open Shannon.Dyadic

variable {n m B k P : ℕ} {E : Set (Torus n)}

/-- One real measurement per physical coordinate suffices. -/
theorem of_readings (f : Fin n → Torus n → ℝ) (hf : ∀ i, Measurable (f i))
    (h : ∀ i x y z, inside E x y z → (∀ j < i, x j = y j ∧ y j = z j) →
      2*f i y ≤ f i x + f i z ∧ (f i x = f i y → (2^B : ℕ) • x i = (2^B : ℕ) • y i)) :
    DyadicRule B E := by
  intro i
  refine (Staged.measure (f i) (hf i) ?_).mono ?_
  · exact fun x y z h' => (h i x y z h'.1 h'.2).1
  · exact fun x y z h' => (h i x y z h'.1.1 h'.1.2).2 h'.2.1

lemma protected_set (h : DyadicRule B E) {K : Set (Torus (m*n))}
    (hK : K ⊆ ((P • ·) ⁻¹' tensor m E)) (ht : Recovers m n P B K) : Separates P K := by
  let g (a : Fin m) (x : Torus (m*n)) := P • groupT m n x a
  have hg (a) : Measurable (g a) := by
    have := (groupT_preserves m n).measurable
    unfold g
    fun_prop
  have hh (x) (hx : x ∈ K) (a) : g a x ∈ E := by
    have he : groupT m n (P • x) a ∈ E := mem_tensor.mp (hK hx) a
    rw [map_nsmul] at he
    exact he
  have ha (x y z) (he : inside K x y z) (a) : inside E (g a x) (g a y) (g a z) := by
    refine ⟨hh _ he.1 a,hh _ he.2.1 a,hh _ he.2.2.1 a,?_⟩
    unfold g
    rw [← smul_add,← smul_add]
    exact congrArg (P • ·) (congrFun (congrArg (groupT m n) he.2.2.2) a)
  let R (i : Fin n) : Weak (Torus (m*n)) :=
    fun x y z => ∀ a, g a x i = g a y i ∧ g a y i = g a z i
  have all (i : Fin n) : Staged (inside K) (R i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      let S : Weak (Torus (m*n)) := fun x y z => inside K x y z ∧ ∀ j < i, R j x y z
      have hs : Staged (inside K) S := by
        have t := Staged.all (U := fun j : {j // j < i} => R j.val) (R := inside K)
          (fun j => ih _ j.property)
        exact ((Staged.done (R := inside K) (S := inside K) (fun _ _ _ hr => hr)).both t).mono
          (fun _ _ _ hr => ⟨hr.1,fun j hj => hr.2 ⟨j,hj⟩⟩)
      let U (a : Fin m) : Weak (Torus (m*n)) := fun x y _ =>
        (2^B : ℕ) • g a x i = (2^B : ℕ) • g a y i
      have hu (a) : Staged S (U a) := ((h i).map (hg a)).weaken fun x y z e =>
        ⟨ha x y z e.1 a,fun j hj => e.2 j hj a⟩
      apply hs.trans
      apply ((Staged.done (R := S) (S := inside K) (fun _ _ _ hr => hr.1)).both
        (Staged.all hu)).mono
      intro x y z e a
      have hi := ht _ _ _ e.1 i (fun j => by
        rw [mul_smul,mul_smul]; exact e.2 j) a
      change g a x i = g a y i at hi
      have hz := congrFun (ha x y z e.1 a).2.2.2 i
      simp only [Pi.add_apply,hi] at hz
      exact ⟨hi,(add_left_cancel hz).symm⟩
  apply (Staged.all all).mono
  intro x y z e
  funext j
  obtain ⟨⟨a,j⟩,rfl⟩ := finProdFinEquiv.surjective j
  exact (e j a).1

theorem reduction (h : DyadicRule B E) (hn : 0 < n) (he : MeasurableSet E) :
    rho^B * volume.real E ^ (n⁻¹ : ℝ) ≤ cT := by
  let D := {r : ℝ | r^B * volume.real E ^ (n⁻¹ : ℝ) ≤ cT}
  have hd : IsClosed D := isClosed_le ((continuous_pow B).mul continuous_const) continuous_const
  suffices hs : dyadicRates ⊆ D from
    closure_minimal hs hd (csSup_mem_closure dyadicRates_nonempty ⟨1,dyadicRates_one⟩)
  rintro _ ⟨k,m,hk,hm,S,hs,rfl⟩
  let P := 2^k
  have hp : 0 < P := by unfold P; positivity
  have ha := (tensor_measurable m he).preimage (stretch (m*n) hp).measurable
  obtain ⟨K,hK,hK',hv,ht⟩ := guard n B hk (dvd_refl P) hs ha
  rw [(stretch _ hp).measureReal_preimage (tensor_measurable m he).nullMeasurableSet,
    tensor_volume _ he] at hv
  have h₁ := (h.protected_set hK ht).rate (Nat.mul_pos hm hn) hp hK'
  apply le_of_pow_le_pow_left₀ (Nat.mul_pos hm hn).ne' cT_pos.le
  rw [mul_pow,← pow_mul,show B*(m*n)=m*(n*B) by ring,pow_mul,
    Real.rpow_inv_natCast_pow (by unfold proportion; positivity) hm.ne',
    mul_comm m n,pow_mul _ n m,Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne']
  apply hv.trans
  rw [mul_comm n m]
  have := pow_le_pow_left₀ (by positivity) h₁ (m*n)
  rwa [Real.rpow_inv_natCast_pow measureReal_nonneg (Nat.mul_pos hm hn).ne'] at this

theorem conditional (h : DyadicRule B E) (hn : 0 < n) (he : MeasurableSet E)
    (hr : rho = 1) : volume.real E ^ (n⁻¹ : ℝ) ≤ cT := by
  simpa only [hr,one_pow,one_mul] using h.reduction hn he

end DyadicRule
end
end Shannon
