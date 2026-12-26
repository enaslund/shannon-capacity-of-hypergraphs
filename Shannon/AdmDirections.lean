module

public import Shannon.AdmDirection
public import Shannon.AdmFaces

@[expose] public section

/-!
# Directions in the signed square

Here the infimum defining the directional price is taken over all
nonnegative centre weights. The normalizations on the axis and on the
diagonal identify it with the two one-dimensional secant infima.
-/
namespace Shannon.Adm
open Tensor Six

variable (V : Global adm)

lemma dir_swap (u v : ℝ) : direction V ![u,v] = direction V ![v,u] := by
  have h (b c : ℝ) : direction V ![b,c] ≤ direction V ![c,b] := by
    apply le_dir
    intro a ha
    change _ ≤ A V a c b - a
    rw [A_swap]
    exact dir_le V _ ha
  exact le_antisymm (h u v) (h v u)

lemma dir_scale {u v k : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hk : 0 ≤ k) :
    direction V ![k*u,k*v] = k*direction V ![u,v] := by
  have scale {b c t : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) :
      direction V ![t*b,t*c] ≤ t*direction V ![b,c] := by
    have h₀ : ∀ i, 0 ≤ ![b,c] i := by intro i; fin_cases i <;> simp [hb,hc]
    have h := (direction_laws V).mix ![t*b,t*c] _ _ t 0 h₀ h₀ ht le_rfl
      (by intro i; fin_cases i <;> simp)
    simpa using h
  refine le_antisymm (scale hu hv hk) ?_
  rcases hk.eq_or_lt with h|h
  · rw [← h]
    have h₀ : ∀ i, 0 ≤ ![(0:ℝ)*u,(0:ℝ)*v] i := by intro i; fin_cases i <;> simp
    simpa using (direction_laws V).lower _ h₀ 0
  · have hs := scale (mul_nonneg hk hu) (mul_nonneg hk hv) (inv_nonneg.mpr hk)
    rwa [inv_mul_cancel_left₀ h.ne',inv_mul_cancel_left₀ h.ne',le_inv_mul_iff₀ h] at hs

lemma dir_left {b c : ℝ} (hb : 0 ≤ b) (_hc : 0 ≤ c) :
    lam V*b ≤ direction V ![b,c] := by
  apply le_dir
  intro a ha
  change _ ≤ A V a b c - a
  rcases hb.eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact sub_nonneg.mpr (Target.signed.lower V ![a,0,c] 0)
  have hS : S V b a ≤ A V a b c := by
    let f : Fin 2 → Fin 3 := ![1,0]
    rw [S,A,Target.ordered.eq V ⟨0,h⟩,Target.signed.eq V ⟨1,h⟩]
    refine V.transport _ _ ⟨f, ?_, ?_⟩
    · change ∀ i j k : Fin 2, Ak 2 (f i) (f j) (f k) → S2 i j k
      unfold f Ak S2
      decide
    · intro i
      fin_cases i <;> rfl
  exact le_sub_iff_add_le'.mpr (((endpointLaws V).sun_estimate b a hb ha).trans hS)


lemma dir_axis : direction V ![1,0] = lam V := by
  apply le_antisymm
  · refine le_csInf (show (EndpointLaws.slopes (S V)).Nonempty from
      ⟨_,1,zero_lt_one,rfl⟩) ?_
    rintro _ ⟨t,ht,rfl⟩
    have h : A V 1 t 0 ≤ S V t 1 := by
      apply le_of_forall_pos_le_add
      intro e he
      exact (A_mono V 1 t 0 t e zero_le_one ht.le le_rfl le_rfl he.le).trans
        (signed_binary V zero_lt_one ht he)
    have he := dir_le V ![t,0] (a := 1) zero_le_one
    have hs : direction V ![t,0] = t*direction V ![1,0] := by
      simpa using dir_scale V zero_le_one (le_refl 0) ht.le
    rw [hs] at he
    rw [le_div_iff₀' ht]
    exact he.trans (sub_le_sub h le_rfl)
  · simpa using dir_left V zero_le_one (le_refl 0)

lemma dir_diag : direction V ![1,1] = nu V := by
  apply le_antisymm
  · refine le_csInf (show (secants V).Nonempty from ⟨_,1,zero_lt_one,rfl⟩) ?_
    rintro _ ⟨t,ht,rfl⟩
    have he := dir_le V ![t,t] (a := 1) zero_le_one
    have hs : direction V ![t,t] = t*direction V ![1,1] := by
      simpa using dir_scale V zero_le_one zero_le_one ht.le
    rw [hs] at he
    exact (le_div_iff₀' ht).mpr he
  · apply le_dir
    intro a ha
    change _ ≤ A V a 1 1 - a
    rcases ha.eq_or_lt with h|h
    · have hc : 1 ≤ A V a 1 1 := Target.signed.lower V ![a,1,1] 1
      linarith [nu_upper V,capacity_Ak_le_two 2]
    · linarith [nu_estimate V h zero_lt_one zero_lt_one]

lemma dir_average {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    nu V*((b+c)/2) ≤ direction V ![b,c] := by
  let z := (b+c)/2
  have h₁ : ∀ i, 0 ≤ ![b,c] i := by intro i; fin_cases i <;> simp [hb,hc]
  have h₂ : ∀ i, 0 ≤ ![c,b] i := by intro i; fin_cases i <;> simp [hb,hc]
  have h := (direction_laws V).mix ![z,z] _ _ (1/2) (1/2) h₁ h₂ (by norm_num)
    (by norm_num) (by intro i; fin_cases i <;> simp [z] <;> linarith)
  have he : direction V ![z,z] = z * nu V := by
    simpa [dir_diag] using dir_scale V zero_le_one zero_le_one (show 0 ≤ z by unfold z; positivity)
  rw [he,dir_swap V c b] at h
  change nu V*z ≤ _
  linarith only [h]

end Shannon.Adm
