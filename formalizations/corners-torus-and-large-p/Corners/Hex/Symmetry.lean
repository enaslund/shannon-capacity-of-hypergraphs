module

public import Corners.Hex.Sector

/-! # Six sectors for a pair of points with sum in the hexagon -/

@[expose] public section
noncomputable section
namespace Corners.Hex
open Set MeasureTheory Gauss
open Riesz (Region)

def axis (x : Plane) := 0 < x.1 ∧ 0 ≤ x.2 ∨ x.1 < 0 ∧ x.2 ≤ 0

lemma split_axis (x : Plane) :
    (axis x ∨ axis (cycle x) ∨ axis (cycle (cycle x))) ↔ x ≠ 0 := by
  simp only [axis,cycle,Ne,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  grind

lemma incompatible (x : Plane) : axis x → ¬axis (cycle x) := by
  simp only [axis,cycle]
  grind

def A := sumsIn D K K ∪ Neg.neg ⁻¹' sumsIn D K K

lemma mem_A (z : Plane × Plane) : z ∈ A ↔ z ∈ sumsIn K K K ∧ axis z.1 := by
  have hn (x : Plane) : -x ∈ K ↔ x ∈ K := by
    simp only [K,mem_ofPred_eq,Prod.fst_neg,Prod.snd_neg,abs_le]
    grind
  simp only [A,mem_union,mem_preimage,sumsIn,mem_ofPred_eq,Prod.fst_neg,Prod.snd_neg,← neg_add,hn]
  have he : (z.1 ∈ D ∨ -z.1 ∈ D) ↔ z.1 ∈ K ∧ axis z.1 := by
    simp only [D,K,mem_ofPred_eq,axis,Prod.fst_neg,Prod.snd_neg,abs_le]
    grind
  tauto

lemma double_sector : Region A ∧ volume.real A = 2*(7/8) := by
  have hn := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hp : MeasurePreserving (Neg.neg : Plane × Plane → Plane × Plane) :=
    (hn.prod hn).prod (hn.prod hn)
  have h := (region.sub sector_meas sub).tri region region.meas
  have hd : Disjoint (sumsIn D K K) (Neg.neg ⁻¹' sumsIn D K K) := by
    intro S hs ht z hz
    have h1 : 0 < z.1.1 := (hs hz).1.1
    have h2 : 0 < -z.1.1 := (ht hz).1.1
    linarith
  refine ⟨h.union (h.pre hp),?_⟩
  rw [A,measureReal_union hd (h.pre hp).meas h.fin (h.pre hp).fin,
    hp.measureReal_preimage h.meas.nullMeasurableSet,sector_area,two_mul]

def rotate := Prod.map cycle cycle

lemma rotation (z : Plane × Plane) : rotate z ∈ sumsIn K K K ↔ z ∈ sumsIn K K K := by
  have hc (x : Plane) : cycle x ∈ K ↔ x ∈ K := by
    simp only [K,cycle,mem_ofPred_eq,abs_le]
    grind
  have he : cycle z.1 + cycle z.2 = cycle (z.1+z.2) := by ext <;> simp [cycle]; ring
  simp [rotate,sumsIn,he,hc]

lemma triples : volume.real (sumsIn K K K) = 6*(7/8) := by
  let B := rotate ⁻¹' A
  let C := rotate ⁻¹' B
  have hb (z) : z ∈ B ↔ z ∈ sumsIn K K K ∧ axis (cycle z.1) := by
    rw [show z ∈ B ↔ rotate z ∈ A from Iff.rfl,mem_A,rotation]; rfl
  have hc (z) : z ∈ C ↔ z ∈ sumsIn K K K ∧ axis (cycle (cycle z.1)) := by
    rw [show z ∈ C ↔ rotate z ∈ B from Iff.rfl,hb,rotation]; rfl
  have d : Disjoint A (B ∪ C) := by
    rw [disjoint_left]
    rintro z hz h
    rw [mem_A] at hz
    rw [mem_union,hb,hc] at h
    rcases h with h|h
    · exact incompatible _ hz.2 h.2
    · exact incompatible _ h.2 (by simpa using hz.2)
  have d' : Disjoint B C := by
    rw [disjoint_left]
    exact fun z h k => incompatible _ ((hb z).mp h).2 ((hc z).mp k).2
  have e : A ∪ (B ∪ C) =ᵐ[volume] sumsIn K K K := by
    have he : ∀ᵐ z : Plane × Plane, z.1 ≠ 0 := by
      rw [ae_iff]
      simp only [ne_eq,not_not]
      rw [show {z : Plane × Plane | z.1 = 0} = ({0} : Set Plane) ×ˢ (univ : Set Plane) by ext; simp]
      rw [Measure.volume_eq_prod,Measure.prod_prod,measure_singleton,zero_mul]
    filter_upwards [he] with z hz
    apply propext
    rw [mem_union,mem_union,mem_A,hb,hc]
    have := (split_axis z.1).mpr hz
    tauto
  have hp : MeasurePreserving rotate := cycle_vol.prod cycle_vol
  obtain ⟨a,ha⟩ := double_sector
  have b : Region B := a.pre hp
  have c : Region C := b.pre hp
  rw [← measureReal_congr e,measureReal_union d (b.union c).meas a.fin (b.union c).fin,
    measureReal_union d' c.meas b.fin c.fin,
    show volume.real C = volume.real B from hp.measureReal_preimage b.meas.nullMeasurableSet,
    show volume.real B = volume.real A from hp.measureReal_preimage a.meas.nullMeasurableSet,ha]
  norm_num

end Corners.Hex
