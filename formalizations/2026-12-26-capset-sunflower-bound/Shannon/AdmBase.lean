module

public import Shannon.Target

@[expose] public section

/-!
# Valuation at the two-arm admissible target

Work with a valuation which is tight at A₂. The endpoint argument for the
ordered and signed sections works independently of the choice of target.
-/

noncomputable section
namespace Shannon.Adm

open Tensor Six Set Target

def adm : Graph := signed.graph ![1,1,1] ⟨0,by norm_num⟩

variable {T : Graph} (V : Global T)

export Target (S A ordered_value section_one S_scale A_swap A_mono
  A_mix A_total A_eq step endpointLaws)

theorem exact_adm (V : Global adm) : V.val adm = capacity (Ak 2) := by
  apply V.exact_unweighted
  change ∀ i : Fin 3, _
  intro i
  fin_cases i <;> simp [adm, Model.graph]

lemma exact_unit (V : Global adm) : A V 1 1 1 = capacity (Ak 2) := by
  rw [A, signed.eq V ⟨0,zero_lt_one⟩]
  exact exact_adm V

lemma binary_face (a b : ℝ) (ha : 0 < a) :
    S V a b ≤ A V b a a := by
  let f : Fin 2 → Fin 3 := ![1,0]
  rw [S, A, ordered.eq V ⟨0,ha⟩, signed.eq V ⟨1,ha⟩]
  refine V.transport _ _ ⟨f, ?_, ?_⟩
  · change ∀ i j k : Fin 2, Ak 2 (f i) (f j) (f k) → S2 i j k
    unfold f Ak S2
    decide
  · intro i
    fin_cases i <;> rfl

open EndpointLaws

theorem sunflower_floor : 1.5 ≤ capacity S2 := by
  obtain ⟨V⟩ := global_exists (Binary.sun 1)
  have L := endpointLaws V
  rw [← Binary.exact_sunflower V, ← section_one]
  linarith [L.sun_estimate 1 1 zero_le_one zero_le_one, L.slope_lower]

theorem baseline : 1.70710678118 < capacity (Ak 2) := by
  obtain ⟨V⟩ := global_exists adm
  have L := endpointLaws V
  rw [← exact_unit V]
  by_contra! h
  have hs : EndpointLaws.slope (S V) ≤ 0.70710678118 := by
    linarith [binary_face V 1 1 zero_lt_one, L.sun_estimate 1 1 zero_le_one zero_le_one]
  have hm := mul_le_mul hs (show A V 1 1 1 - 1 ≤ 0.70710678118 by linarith)
    (sub_nonneg.mpr (L.signed_unit 1 zero_le_one)) (by norm_num)
  linarith [L.signed_section zero_lt_one]

end Shannon.Adm
