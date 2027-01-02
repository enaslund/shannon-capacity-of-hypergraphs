module

public import Shannon.Projected

@[expose] public section

/-! # Grouping copies and aligning word lengths -/

noncomputable section
namespace Shannon
open MeasureTheory Set

variable {G : Type} [MeasureSpace G] [IsProbabilityMeasure (volume : Measure G)]

namespace projected

lemma uncurry (G : Type) [MeasureSpace G] [IsProbabilityMeasure (volume : Measure G)]
    (m n : ℕ) : MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin n) G).symm := by
  let e := (MeasurableEquiv.curry (Fin m) (Fin n) G).symm
  refine ⟨e.measurable,?_⟩
  symm
  rw [volume_pi]
  apply Measure.pi_eq
  intro s _
  have he : e ⁻¹' (univ.pi s) =
      univ.pi (fun i => univ.pi (fun j => s (i,j))) := by
    ext x
    simp [mem_pi,e]
  rw [MeasurableEquiv.map_apply,he,Fintype.prod_prod_type,volume_pi,Measure.pi_pi]
  simp_rw [volume_pi,Measure.pi_pi]

def flatten (G : Type) [MeasureSpace G] (m n : ℕ) :
    (Fin m → Fin n → G) ≃ᵐ (Fin (m*n) → G) :=
  (MeasurableEquiv.curry _ _ G).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => G) finProdFinEquiv)

lemma flatten_mp (m n : ℕ) : MeasurePreserving (flatten G m n) :=
  (volume_measurePreserving_piCongrLeft (fun _ => G) finProdFinEquiv).comp
    (uncurry G _ _)

variable [AddCommGroup G] {A : Set G} {m n : ℕ} {v : ℝ}

lemma ungroup (h : Projects (boxPower m (boxPower n A)) v) :
    Projects (boxPower (m*n) A) v := by
  apply h.pull _ ((flatten_mp m n).symm _) (fun _ _ => rfl)
  intro x hx
  apply mem_boxPower.mpr
  intro i
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  exact mem_boxPower.mp (mem_boxPower.mp hx j) k

lemma group (h : Projects (boxPower (m*n) A) v) :
    Projects (boxPower m (boxPower n A)) v := by
  have eq (x : Fin m → Fin n → G) (i j) :
      flatten G m n x (finProdFinEquiv (i,j)) = x i j := by
    simp only [flatten,MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  apply h.pull _ (flatten_mp m n)
  · intro x y
    funext i
    obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
    rw [Pi.add_apply,eq,eq,eq]
    rfl
  intro x hx
  refine mem_boxPower.mpr fun i => mem_boxPower.mpr fun j => ?_
  exact (eq x i j) ▸ mem_boxPower.mp hx (finProdFinEquiv (i,j))

lemma repeat_length (hv : 0 ≤ v) (h : Projects (boxPower n A) (v^n)) (m : ℕ) :
    Projects (boxPower (m*n) A) (v^(m*n)) := by
  rw [pow_mul']
  exact ungroup (h.power (pow_nonneg hv _) m)

lemma pow_zero_eq (A : Set G) : projected (boxPower 0 A) = 1 := by
  apply le_antisymm
  · apply upper
    rintro r ⟨_,n,hn,_,_,_,_,K,_,_,_,hv⟩
    apply le_of_pow_le_pow_left₀ hn.ne' zero_le_one
    rw [one_pow]
    exact hv.trans (by simp)
  · refine lower one_pos zero_le_one ⟨1,1,one_pos,one_pos,univ,MeasurableSet.univ,
      fun x _ => mem_boxPower.mpr (fun _ => mem_boxPower.mpr fun i => i.elim0),
      ⟨fun _ => 0,measurable_const,?_⟩,by simp⟩
    intro x _ y _ z _ _
    exact ⟨by norm_num,fun _ => Subsingleton.elim _ _⟩

theorem power (A : Set G) (n : ℕ) : projected (boxPower n A) = projected A ^ n := by
  rcases n.eq_zero_or_pos with rfl|hn
  · rw [pow_zero_eq,pow_zero]
  apply le_antisymm
  · apply upper
    rintro r ⟨hr,m,hm,h⟩
    apply le_of_pow_le_pow_left₀ hm.ne' (pow_nonneg (nonneg A) _)
    rw [← pow_mul,mul_comm n m]
    exact bound (Nat.mul_pos hm hn) (pow_nonneg hr _) (ungroup h)
  have hb := nonneg (boxPower n A)
  have h : projected A ≤ projected (boxPower n A) ^ (n⁻¹ : ℝ) := by
    apply upper
    rintro r ⟨hr,m,hm,hs⟩
    apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
    rw [Real.rpow_inv_natCast_pow hb hn.ne']
    apply lower hm (pow_nonneg hr _)
    have he := repeat_length hr hs n
    rw [mul_comm n m] at he
    rw [← pow_mul,mul_comm n m]
    exact group he
  exact (pow_le_pow_left₀ (nonneg _) h _).trans_eq (Real.rpow_inv_natCast_pow hb hn.ne')

end projected
end Shannon
end
