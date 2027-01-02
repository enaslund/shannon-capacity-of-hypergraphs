module

public import Corners.Transfer.Section

/-!
# Simultaneously tracking a finite list of phases

For arbitrarily large i, the same bounded measurable integer J(x) approximates
qx in the given rotation and has a small additive defect at every listed
frequency. Only the list length needs to be uniform in i.
-/

public section
noncomputable section
namespace Corners.Transfer
open Finset Filter Topology

lemma select_int {X : Type} [MeasurableSpace X] {P : ℤ → X → Prop}
    (hm : ∀ j, MeasurableSet {x | P j x}) (he : ∀ x, ∃ j, P j x) :
    ∃ J : X → ℤ, Measurable J ∧ ∀ x, P (J x) x := by
  classical
  let p (n : ℕ) := P (Equiv.intEquivNat.symm n)
  have h (x : X) : ∃ n, p n x := by
    obtain ⟨j,hj⟩ := he x
    exact ⟨Equiv.intEquivNat j,by simpa [p] using hj⟩
  exact ⟨_, Measurable.find (f := fun n _ => Equiv.intEquivNat.symm n)
    (fun _ => measurable_const) (fun n => hm _) h, fun x => Nat.find_spec (h x)⟩

variable {d : ℕ} {ι : Type} [Fintype ι] {θ : Torus d} {ρ : ℝ}

lemma defect {G : Type} [SeminormedAddCommGroup G] {L : Torus d →+ G} {z : G}
    {J : Torus d → ℤ} (h : ∀ t, ‖J t • z - L t‖ < ρ/3) (x y : Torus d) :
    ‖(J x + J y - J (x+y)) • z‖ < ρ := by
  have e : (J x + J y - J (x+y)) • z =
      (J x • z - L x) + (J y • z - L y) - (J (x+y) • z - L (x+y)) := by
    rw [sub_smul,add_smul,map_add]; abel
  rw [e]
  have t := (norm_sub_le _ _).trans (add_le_add_left
    (norm_add_le (J x • z - L x) (J y • z - L y)) ‖J (x+y) • z - L (x+y)‖)
  linarith [h x,h y,h (x+y)]

theorem track (hθ : DenseRange (fun j : ℤ => j • θ)) (hρ : 0 < ρ)
    (z : ℕ → ι → UnitAddCircle) (K : ℕ) :
    ∃ i ≥ K, ∃ (q : ℕ) (J : Torus d → ℤ), 0 < q ∧ Measurable J ∧
      (∀ x, -(i:ℤ) ≤ J x ∧ J x ≤ i) ∧ (∀ x, ‖J x • θ - q • x‖ < ρ) ∧
      ∀ x y a, ‖(J x + J y - J (x+y)) • z i a‖ < ρ := by
  let γ (i : ℕ) : UnitAddTorus (Fin d ⊕ ι) := Sum.elim θ (z i)
  obtain ⟨g,φ,hφ,hg⟩ := CompactSpace.tendsto_subseq γ
  have he (j : Fin d) : g (.inl j) = θ j :=
    tendsto_nhds_unique (tendsto_pi_nhds.mp hg (.inl j)) tendsto_const_nhds
  obtain ⟨q,L,hq,hL,he',hl⟩ := torus_section hθ Sum.inl he
  obtain ⟨R,hR⟩ := section_cover hL hl (by positivity : 0 < ρ/6)
  obtain ⟨J,hm,hJ⟩ := select_int (P := fun j x =>
      j ∈ Icc (-(R:ℤ)) R ∧ ‖j • g - L x‖ < ρ/6) (fun j =>
        (MeasurableSet.const _).inter (isOpen_lt (show Continuous (fun x => ‖j • g - L x‖) by fun_prop) continuous_const).measurableSet)
    hR
  have hu : ∀ᶠ i in atTop, ∀ j ∈ Icc (-(R:ℤ)) R, ‖j • γ (φ i) - j • g‖ < ρ/6 :=
    (Finset.eventually_all _).mpr fun j _ => (Metric.tendsto_nhds.mp (hg.zsmul j)
      _ (by positivity : 0 < ρ/6)).mono fun i hi => by rwa [← dist_eq_norm]
  obtain ⟨i,hri,hi⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop (max K R))).and hu).exists
  obtain ⟨hk,hr⟩ := max_le_iff.mp hri
  have ha (x) : ‖J x • γ (φ i) - L x‖ < ρ/3 := by
    have k := norm_sub_le_norm_sub_add_norm_sub (J x • γ (φ i)) (J x • g) (L x)
    linarith [hi _ (hJ x).1,(hJ x).2]
  refine ⟨φ i,hk,q,J,hq,hm,fun x => ?_,fun x => ?_,fun x y a => ?_⟩
  · have := mem_Icc.mp (hJ x).1
    omega
  · refine (pi_norm_lt_iff hρ).mpr fun j => ?_
    have h := (norm_le_pi_norm _ (Sum.inl j)).trans_lt (ha x)
    simp only [Pi.sub_apply,Pi.smul_apply,γ,Sum.elim_inl,he'] at h
    exact h.trans (by linarith)
  · exact (norm_le_pi_norm _ (Sum.inr a)).trans_lt (defect ha x y)

end Corners.Transfer
