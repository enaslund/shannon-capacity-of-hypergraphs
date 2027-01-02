module

public import Shannon.Terminal

@[expose] public section

/-! # The projected block inequality with and without an extra factor -/

namespace Shannon
noncomputable section
open Set MeasureTheory Alphabet

namespace Prices

variable [p : Policy] (V : Prices)

lemma congr {A B : Alphabet} (f : A ≃ᵐ B) (hm : MeasurePreserving f)
    (ha : ∀ x y, f (x+y) = f x + f y) (hs : ∀ x, f x ∈ B.support ↔ x ∈ A.support) :
    V.val A = V.val B := by
  have eq (X : Alphabet) : (B ⊗ₐ X).value = (A ⊗ₐ X).value :=
    Alphabet.equiv (f.prodCongr (MeasurableEquiv.refl _)) (hm.prod (MeasurePreserving.id _))
      (fun _ _ => Prod.ext (ha _ _) rfl) (fun _ => and_congr (hs _) Iff.rfl)
  exact (V.mono fun X => (eq X).ge).antisymm (V.mono fun X => (eq X).le)

def torus (n : ℕ) (A : Set (Torus n)) := V.pay (region univ MeasurableSet.univ) A

variable {n d e : ℕ} {A : Set (Torus d)} {B : Set (Torus e)}

lemma torus_eq (ha : MeasurableSet A) : V.torus d A = V.val (region A ha) := by
  simp [torus,pay,cut,region,ha]

lemma joined_val (ha : MeasurableSet A) (hb : MeasurableSet B) :
    V.torus (d+e) (joined A B) = V.torus d A * V.torus e B := by
  have hm : MeasurableSet (joined A B) :=
    (ha.prod hb).preimage (splitT_preserves d e).measurable
  rw [V.torus_eq hm,V.torus_eq ha,V.torus_eq hb,← V.prod]
  exact V.congr (splitEquiv d e) (splitT_preserves d e) (fun _ _ => rfl) (fun _ => Iff.rfl)

lemma blocks (hp : p.unrestricted) {ι : Type} [Fintype ι] {a b : ι → ℕ} {T : Set (Torus n)}
    (ht : MeasurableSet T) {P : ∀ i, Set (Torus (a i))} {Q : ∀ i, Set (Torus (b i))}
    (h : OrderedBlocks p.split T P Q) :
    ∑ i, volume.real (P i) * V.torus (b i) (Q i) ≤ V.torus n T := by
  obtain ⟨E,he,hd,hr⟩ := h
  have bound := V.partition (A := region univ MeasurableSet.univ) ht
    (fun i => (he i).2.2.1) hd (fun i => (he i).2.2.2.1) hr.tested
  apply le_trans _ bound
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨ha,hb,hm,_,h⟩ := he i
  change volume.real _ * _ ≤ V.torus n (E i)
  rw [V.torus_eq hb,V.torus_eq hm]
  exact V.weighted measureReal_nonneg (h.lower hp hm ha hb)

end Prices

variable {split : Prop} {n : ℕ} {A : Set (Torus n)}

theorem OrderedBlocks.prices (ok : split → rho = 1) (ha : MeasurableSet A) :
    ∃ W : ∀ n, Set (Torus n) → ℝ,
      W n A = projected A ∧
      (∀ d E, MeasurableSet E → projected E ≤ W d E ∧ W d E ≤ volume.real E) ∧
      (∀ d E F, MeasurableSet E → MeasurableSet F → E ⊆ F → W d E ≤ W d F) ∧
      (∀ d e E F, MeasurableSet E → MeasurableSet F →
        W (d+e) (joined E F) = W d E * W e F) ∧
      ∀ {m : ℕ} {ι : Type} [Fintype ι] {a b : ι → ℕ} {T : Set (Torus m)}, MeasurableSet T →
        ∀ {P : ∀ i, Set (Torus (a i))} {Q : ∀ i, Set (Torus (b i))},
          OrderedBlocks split T P Q →
            ∑ i, volume.real (P i) * W (b i) (Q i) ≤ W m T := by
  let _ : Policy := ⟨split,true⟩
  obtain ⟨V,hV⟩ := Prices.exists_at (region A ha)
  refine ⟨V.torus,?_,?_,fun _ _ _ he hf => V.pay_mono (A := region univ MeasurableSet.univ) he hf,fun _ _ _ _ => V.joined_val,
    fun ht _ _ h => V.blocks rfl ht h⟩
  · rw [V.torus_eq ha,hV]
    exact (Coordinates.region ha).cost_eq rfl ok
  intro d E he
  rw [V.torus_eq he]
  exact ⟨V.projected_le rfl (region E he),(V.bounds _).2⟩

theorem OrderedBlocks.capacities {ι : Type} [Fintype ι] {d e : ι → ℕ}
    {P : ∀ i, Set (Torus (d i))} {Q : ∀ i, Set (Torus (e i))}
    (ok : split → rho = 1) (ha : MeasurableSet A) (h : OrderedBlocks split A P Q) :
    (∑ i, volume.real (P i) * projected (Q i)) ≤ projected A ∧
    ∀ {k : ℕ} {D : Set (Torus k)}, MeasurableSet D →
      ∑ i, volume.real (P i) * projected (Q i ×ˢ D) ≤ projected (A ×ˢ D) := by
  let _ : Policy := ⟨split,true⟩
  have hm (i) : MeasurableSet (Q i) := by
    obtain ⟨_,he,_⟩ := h
    exact (he i).2.1
  constructor
  · obtain ⟨V,hV⟩ := Prices.exists_at (region A ha)
    have hb : V.torus n A = projected A :=
      (V.torus_eq ha).trans (hV.trans ((Coordinates.region ha).cost_eq rfl ok))
    rw [← hb]
    apply le_trans _ (V.blocks rfl ha h)
    apply Finset.sum_le_sum
    intro i _
    rw [V.torus_eq (hm i)]
    exact mul_le_mul_of_nonneg_left (V.projected_le rfl (region _ (hm i))) measureReal_nonneg
  intro k D hd
  obtain ⟨V,hV⟩ := Prices.exists_at (region A ha ⊗ₐ region D hd)
  have hc : V.torus n A * V.val (region D hd) = projected (A ×ˢ D) := by
    rw [V.torus_eq ha,← V.prod,hV]
    exact ((Coordinates.region ha).prod (Coordinates.region hd)).cost_eq rfl ok
  rw [← hc]
  apply le_trans _ (mul_le_mul_of_nonneg_right (V.blocks rfl ha h) (V.nonnegative _))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc,V.torus_eq (hm i),← V.prod]
  exact mul_le_mul_of_nonneg_left (V.projected_le rfl (region _ (hm i) ⊗ₐ region D hd))
    measureReal_nonneg

end
end Shannon
