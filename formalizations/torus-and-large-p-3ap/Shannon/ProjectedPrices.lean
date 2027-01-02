module

public import Shannon.StagePrice

@[expose] public section

/-! # Simultaneous prices at the unrestricted projected capacity -/

namespace Shannon
open Set MeasureTheory Alphabet
noncomputable section

lemma inverse_add {G H : Type} [Add G] [Add H] [MeasurableSpace G] [MeasurableSpace H]
    {f : G ≃ᵐ H} (ha : ∀ x y, f (x+y) = f x + f y) (x y) :
    f.symm (x+y) = f.symm x + f.symm y := by
  apply f.injective
  rw [f.apply_symm_apply,ha,f.apply_symm_apply,f.apply_symm_apply]

variable [p : Policy] {A : Alphabet}

lemma Projects.value_le {v : ℝ} (h : Projects A.support v)
    (hp : p.unrestricted) : v ≤ A.value := by
  obtain ⟨M,L,hM,hL,K,hK,hk,⟨f,hf,hs⟩,hv⟩ := h
  have hc : Captures L K := by
    refine .read f hf (fun _ _ _ a => (hs _ a.1 _ a.2.1 _ a.2.2.1 a.2.2.2).1) (.done ?_)
    rintro x y z ⟨⟨hx,hy,hz,e⟩,he⟩
    obtain ⟨h₁,h₂⟩ := hs _ hx _ hy _ hz e
    exact h₂ (h₁.antisymm he)
  obtain ⟨a,ha⟩ := cofinal hp hM
  have hd : a ∣ multiplier M := by rw [ha]; exact dvd_mul_left _ _
  let g : A →+ A := a • AddMonoidHom.id A
  have hm : MeasurePreserving g := A.scale a (Nat.pos_of_dvd_of_pos hd (multiplier_pos M))
  apply hv.trans
  rw [← hm.measureReal_preimage hK.nullMeasurableSet]
  apply Accepts.le (k := M)
  refine ⟨hK.preimage hm.measurable,?_,L+M,hc.preimage g hm.measurable ?_⟩
  · intro x hx
    rw [ha,mul_smul]
    exact hk _ hx
  intro x y he
  apply smul_of_dvd ((Nat.mul_dvd_mul (cofinal hp hL) hd).trans (multiplier_mul L M))
  rw [mul_smul,mul_smul]
  exact he

theorem Prices.projected_le (V : Prices) (hp : p.unrestricted) (A : Alphabet) :
    projected A.support ≤ V.val A := by
  apply projected.upper
  rintro r ⟨hr,n,hn,h⟩
  obtain ⟨f,hf,ha,hs⟩ := alphabet_powers A n
  apply le_of_pow_le_pow_left₀ hn.ne' (V.nonnegative _)
  rw [← V.power_val]
  apply le_trans _ (V.bounds _).1
  apply Projects.value_le _ hp
  refine h.pull _ (hf.symm f) (inverse_add ha) ?_
  intro x hx
  simpa only [f.apply_symm_apply] using (hs (f.symm x)).mpr (mem_boxPower.mp hx)

namespace Alphabet

/-- Coordinates in a torus, including the empty product. -/
def Coordinates (A : Alphabet) :=
  ∃ d : ℕ, ∃ f : Torus d ≃ᵐ A, MeasurePreserving f ∧ ∀ x y, f (x+y) = f x+f y

omit p in
lemma Coordinates.region {d} {E : Set (Torus d)} (he : MeasurableSet E) :
    Coordinates (Alphabet.region E he) :=
  ⟨d,MeasurableEquiv.refl _,MeasurePreserving.id _,fun _ _ => rfl⟩

omit p in
lemma Coordinates.circle {E : Set UnitAddCircle} (he : MeasurableSet E) :
    Coordinates (Alphabet.circle E he) :=
  ⟨1,_,volume_preserving_piUnique (fun _ : Fin 1 => UnitAddCircle),fun _ _ => rfl⟩

abbrev splitEquiv (d e : ℕ) : Torus (d+e) ≃ᵐ Torus d × Torus e :=
  (MeasurableEquiv.piCongrLeft (fun _ => UnitAddCircle)
    (finSumFinEquiv (m := d) (n := e))).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ => UnitAddCircle)

omit p in
lemma Coordinates.prod {B : Alphabet} (ha : A.Coordinates) (hb : B.Coordinates) :
    (A ⊗ₐ B).Coordinates := by
  obtain ⟨d,f,hf,hf'⟩ := ha
  obtain ⟨e,g,hg,hg'⟩ := hb
  let q := splitEquiv d e
  refine ⟨d+e,q.trans (f.prodCongr g),(hf.prod hg).comp (splitT_preserves d e),?_⟩
  exact fun x y => Prod.ext (hf' (q x).1 (q y).1) (hg' (q x).2 (q y).2)

omit p in
lemma Coordinates.power (ha : A.Coordinates) (n : ℕ) : (A.power n).Coordinates := by
  induction n with
  | zero => exact Coordinates.region MeasurableSet.univ
  | succ n ih => exact ha.prod ih

lemma Coordinates.value_le_projected (ha : A.Coordinates) (ok : p.split → rho = 1) :
    A.value ≤ projected A.support := by
  obtain ⟨d,f,hf,hg⟩ := ha
  let B := Alphabet.region _ (A.measurable.preimage hf.measurable)
  apply le_trans (move (B := B) hf f.injective hg (fun _ => id))
  refine le_trans ?_ (projected.pull (A := A.support) (B := B.support)
    _ (hf.symm f) (inverse_add hg) ?_)
  · apply bound
    rintro k E ⟨he,hk,s,h⟩
    exact projected.captured (multiplier_pos k) (multiplier_pos s) he hk h ok
  intro x hx
  change f (f.symm x) ∈ A.support at hx
  rwa [f.apply_symm_apply] at hx

theorem Coordinates.cost_le_projected (ha : A.Coordinates) (ok : p.split → rho = 1) :
    A.cost ≤ projected A.support := by
  apply cost_le (projected.nonneg _)
  intro n _
  obtain ⟨f,hf,hg,hs⟩ := alphabet_powers A n
  apply ((ha.power n).value_le_projected ok).trans
  rw [← projected.power]
  exact projected.pull f hf hg fun x hx => mem_boxPower.mpr ((hs x).mp hx)

theorem Coordinates.cost_eq (ha : A.Coordinates) (hp : p.unrestricted)
    (ok : p.split → rho = 1) : A.cost = projected A.support := by
  obtain ⟨V,hV⟩ := Prices.exists_at A
  exact (ha.cost_le_projected ok).antisymm ((V.projected_le hp A).trans_eq hV)

theorem full_torus (ok : p.split → rho = 1) : full.cost ≤ cT :=
  ((Coordinates.circle MeasurableSet.univ).cost_le_projected ok).trans_eq projected.full

end Alphabet
end
end Shannon
