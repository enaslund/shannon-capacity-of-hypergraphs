module

public import F7AP.Twist

/-!
# Separation at the scalar coordinate

One digit z controls an arbitrary positive number of blocks. A letter
over zero needs only one eligible block, which may depend on the letter.
The auxiliary coordinates play no role in separating the two cases.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five

abbrev Extra := U × P
abbrev Ambient (k : ℕ) := K × (Fin k → B) × (Fin k → T) × Extra

namespace Scalar
variable {k : ℕ}

def price (z : K) : Score :=
  if z = 0 then (12, 0) else if z^3 = 1 then (10, 8) else (0, 13)

def tag (z : K) := decide (z ≠ 0)

/-- The six bad orderings have the same reciprocal set up to scaling. -/
def Exception (z : Row K) : Prop :=
  (∃ j, z j = 0) ∧ ∃ t : K, t^3 = 1 ∧
    ∀ s : K, special s → ∃ i, z i ≠ 0 ∧ (z i)⁻¹ = t*s

instance (z : Row K) : Decidable (Exception z) := by unfold Exception; infer_instance

instance (f : Row Bool) : Decidable (Same f) := by unfold Same; infer_instance

private theorem checked :
    ∀ a d : K, let z i := a + slot i * d
    Scored (fun i => price (z i)) (Same (fun i => tag (z i))) ∨ Exception z := by
  decide +kernel

/-- Reparametrize a block by the scalar, using a zero as origin. -/
private theorem by_scalar {z : Row K} {f : Row B} (hz : AP z) (hf : AP f)
    (j : Fin 5) (hj : z j = 0) (hn : ∃ i, z i ≠ 0) :
    ∃ c : B, ∀ i, z i ≠ 0 → (z i)⁻¹ • f i = c + (z i)⁻¹ • f j := by
  obtain ⟨d, hd⟩ := hz
  obtain ⟨v, hv⟩ := hf
  have eq (i) : z i = (slot i - slot j) * d := by
    rw [hd i, sub_mul]
    have h₀ := hd j
    rw [hj, smul_eq_mul] at h₀
    rw [smul_eq_mul, eq_neg_of_add_eq_zero_left h₀.symm]
    ring
  have hne : d ≠ 0 := by
    obtain ⟨i, hi⟩ := hn
    exact fun h => hi (by rw [eq i, h, mul_zero])
  refine ⟨d⁻¹ • v, fun i hi => ?_⟩
  have he : f i = z i • d⁻¹ • v + f j := by
    rw [eq i, ← mul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one, sub_smul, hv i, hv j]
    abel
  rw [he, smul_add, inv_smul_smul₀ hi]

def Good (a : Ambient k) : Prop :=
  (a.1 ≠ 0 → ∀ j, Allowed a.1⁻¹ (normal a.1⁻¹ (a.1⁻¹ • a.2.1 j))) ∧
  (a.1 = 0 → ∃ j, Eligible (a.2.1 j))

private theorem scored {f : Row (Ambient k)} (ha : AP f) (hg : ∀ i, Good (f i)) :
    Scored (fun i => price (f i).1) (Same (fun i => tag (f i).1)) := by
  have test (z : Row K) (hz : AP z) :
      Scored (fun i => price (z i)) (Same (fun i => tag (z i))) ∨ Exception z := by
    obtain ⟨d, hd⟩ := hz
    rw [show z = fun i => z 0 + slot i * d from funext hd]
    exact checked _ _
  rcases test _ ha.fst with good | ⟨⟨j, hj⟩, t, h₃, h⟩
  · exact good
  obtain ⟨l, hl⟩ := (hg j).2 hj
  obtain ⟨i, hi, _⟩ := h 1 (by decide)
  obtain ⟨c, hc⟩ := by_scalar ha.fst (ha.snd.fst.eval l) j hj ⟨i, hi⟩
  apply False.elim
  apply no_four hl c t h₃
  intro s hs
  obtain ⟨u, hu, hu'⟩ := h s hs
  rw [← hu', ← hc u hu]
  exact (hg u).1 hu l

theorem dimension (k : ℕ) : (space (Ambient k)).val = x ^ (13*k+7) := by
  apply space_val _ _ (by omega)
  simp [Ambient, Extra, B, U, P, T, Module.finrank_prod, Module.finrank_pi_fintype]
  ring

/-- Add the nonzero and zero contributions in the common ambient space. -/
theorem separate {α β : Type} [Fintype α] [Fintype β]
    (u : α → Ambient k) (w : β → Ambient k)
    (hu : ∀ a, (u a).1 ≠ 0 ∧ Good (u a))
    (hw : ∀ b, (w b).1 = 0 ∧ Good (w b)) :
    ((space _).pull u).val + ((space _).pull w).val ≤ x ^ (13*k+7) := by
  let F := Sum.elim u w
  have ok (a) : Good (F a) := by
    cases a with
    | inl a => exact (hu a).2
    | inr b => exact (hw b).2
  let H := (space _).pull F
  let G : Model (α ⊕ β) :=
    ⟨fun t => H.edge t ∧ Same (fun i => tag (F (t i)).1), fun a => ⟨H.diag a, fun _ => rfl⟩⟩
  have step : G.val ≤ H.val :=
    H.score G (fun a => price (F a).1) (fun t h =>
      (scored (f := fun i => F (t i)) h (fun _ => ok _)).imp (fun e => ⟨h, e⟩))
  rw [← dimension]
  refine le_trans ?_ (step.trans ((space _).pull_le F))
  exact Model.separated _ _ G Sum.inl Sum.inr (fun a => tag (F a).1)
    (fun a => decide_eq_true (hu a).1) (fun b => decide_eq_false (not_not.mpr (hw b).1))
    (fun _ h => h.2) (fun _ h => h.1) (fun _ h => h.1)

end Scalar
end Shannon.Five
