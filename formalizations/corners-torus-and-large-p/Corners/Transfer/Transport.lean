module

public import Corners.Transfer.Cyclic
public import Corners.Transfer.Phases

/-!
# Transporting three colorings to the torus

Fix the integer-valued map from the phase lemma and average over two base
points. At each pair of torus arguments, the discrepancy in the third
argument is a displacement covered by the Fourier estimate.
-/

public section
noncomputable section
namespace Corners.Transfer
open Orbit Finset MeasureTheory Filter
open scoped Classical

variable {b ρ : ℝ} {d n : ℕ} {θ : Torus d} {A : Type}

lemma average {I X : Type} [Fintype I] [Nonempty I] [MeasureSpace X]
    [IsProbabilityMeasure (volume : Measure X)] (S : I → Set X)
    (hm : ∀ i, MeasurableSet (S i)) (h : ∀ x : X, b * Fintype.card I ≤
      ((univ.filter (fun i => x ∈ S i)).card:ℝ)) :
    ∃ i, b ≤ volume.real (S i) := by
  let f (i : I) := (S i).indicator (1 : X → ℝ)
  have hi (i : I) (_ : i ∈ univ) : Integrable (f i) := (integrable_const _).indicator (hm i)
  have ht := integral_mono (integrable_const (b * Fintype.card I))
    (integrable_finsetSum univ hi) (fun x => by
      simpa only [f,Set.indicator, Pi.one_apply,← sum_boole] using h x)
  rw [integral_const,probReal_univ,one_smul,integral_finsetSum _ hi,mul_comm,← card_univ,
    ← nsmul_eq_mul,← sum_const] at ht
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty ht
  exact ⟨i,hi.trans_eq (integral_indicator_one (hm i))⟩

lemma cyclic_translate {m : ℕ} [NeZero m] (P : Test A (ZMod m)) {J : Torus d → ℤ}
    (hm : Measurable J) (hk : ∀ x y, b ≤ score P ↑(J x + J y - J (x+y))) :
    ∃ (u v : ZMod m) (S : Block d), MeasurableSet S ∧ b ≤ volume.real S ∧
      ∀ x y, (x,y) ∈ S → P.ok (u+J x) (v+J y) (u+v+J (x+y)) := by
  let E (a : ZMod m × ZMod m) : Block d :=
    {z | P.ok (a.1+J z.1) (a.2+J z.2) (a.1+a.2+J (z.1+z.2))}
  have he (a : ZMod m × ZMod m) : MeasurableSet (E a) := by
    let F : Set (ℤ × ℤ × ℤ) :=
      {j | P.ok (a.1+j.1) (a.2+j.2.1) (a.1+a.2+j.2.2)}
    have hf : MeasurableSet F := F.to_countable.measurableSet
    let j (z : Torus d × Torus d) := (J z.1,J z.2,J (z.1+z.2))
    change MeasurableSet (j ⁻¹' F)
    exact hf.preimage (show Measurable j from (hm.comp measurable_fst).prodMk ((hm.comp measurable_snd).prodMk
      (hm.comp (measurable_fst.add measurable_snd))))
  have hv (z : Torus d × Torus d) : b * Fintype.card (ZMod m × ZMod m) ≤
      ((univ.filter (fun a => z ∈ E a)).card:ℝ) := by
    have ht := hk z.1 z.2
    have hpos := NeZero.pos m
    rw [Int.cast_sub,Int.cast_add,shift_mean,double_mean,
      le_div_iff₀ (by positivity)] at ht
    rw [Fintype.card_prod,ZMod.card,← sq,Nat.cast_pow]
    exact ht
  obtain ⟨⟨u,v⟩,hu⟩ := average E he hv
  exact ⟨u,v,E (u,v),he _,hu,fun _ _ h => h⟩

lemma translate (P : Test A ℤ) {J : Torus d → ℤ} (hm : Measurable J)
    (hj : ∀ x, -(n:ℤ) ≤ J x ∧ J x ≤ n)
    (hk : ∀ x y, b ≤ score (encode P n) ↑(J x + J y - J (x+y))) :
    ∃ (u v : ℤ) (S : Block d), MeasurableSet S ∧ b ≤ volume.real S ∧
      ∀ x y, (x,y) ∈ S → P.ok (u+J x) (v+J y) (u+v+J (x+y)) := by
  obtain ⟨u,v,S,he,hu,ht⟩ := cyclic_translate (encode P n) hm hk
  exact ⟨u.valMinAbs,v.valMinAbs,S,he,hu,fun x y h =>
    decode (hj x) (hj y) (hj (x+y)) (ht x y h)⟩

/-- A fixed absolute loss suffices since the dimension tends to infinity. -/
theorem transport [Fintype A] (hθ : DenseRange (fun j : ℤ => j • θ)) (hρ : 0 < ρ)
    (hb : 0 < b) (P : ℕ → Test A ℤ)
    (hp : ∀ᶠ n in atTop, b/4 * area n ≤ ((passes (P n) n).card:ℝ)) :
    ∃ (n q : ℕ) (J : Torus d → ℤ) (u v : ℤ) (S : Block d), 0 < q ∧ Measurable J ∧
      (∀ x, ‖J x • θ - q • x‖ < ρ) ∧ MeasurableSet S ∧ b/512 ≤ volume.real S ∧
      ∀ x y, (x,y) ∈ S → (P n).ok (u+J x) (v+J y) (u+v+J (x+y)) := by
  have : Nonempty A := ⟨(P 0).left 0⟩
  obtain ⟨N,r,hr,h⟩ := controls (Bool × A) (by positivity : 0 < b/512)
  obtain ⟨K,hK⟩ := eventually_atTop.mp hp
  choose z hz using fun n => h (encode (P n) n)
  obtain ⟨n,hn,q,J,hq,hm,hj,he,hd⟩ := track hθ (lt_min hρ hr) z K
  have hl : b/256 ≤ score (encode (P n) n) 0 := by
    apply le_trans _ (score_lower (P n) n)
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (hK n hn)
    unfold area
    calc
      _ ≤ b/256 * (8*(2*n+1:ℝ))^2 := by gcongr; linarith
      _ = _ := by ring
  have ht (x y) : b/512 ≤ score (encode (P n) n) ↑(J x + J y - J (x+y)) := by
    have hd' := hz n _ (fun a => (hd x y a).trans_le (min_le_right _ _))
    linarith
  obtain ⟨u,v,S,hS,hv,hu⟩ := translate (P n) hm hj ht
  exact ⟨n,q,J,u,v,S,hq,hm,fun x => (he x).trans_le (min_le_left _ _),hS,hv,hu⟩

end Corners.Transfer
