module

public import Shannon.Fixed.Deletion

@[expose] public section

/-! # Products remove the constant factor in a density bound -/

namespace Shannon.Dyad
open Finset
noncomputable section

variable {q d n : ℕ} [NeZero q]

def blocks (q d n : ℕ) : Space q (d*n) ≃ (Fin d → Space q n) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)

def copies (d : ℕ) (A : Finset (Space q n)) : Finset (Space q (d*n)) :=
  (Fintype.piFinset fun _ : Fin d => A).map (blocks q d n).symm.toEmbedding

omit [NeZero q] in
lemma Safe.copies {A : Finset (Space q n)} (h : Safe A) (d : ℕ) : Safe (copies d A) := by
  intro x hx y hy z hz he
  simp only [Dyad.copies,mem_map_equiv,Equiv.symm_symm,Fintype.mem_piFinset] at hx hy hz
  have hh (i : Fin d) : Even (blocks q d n x i - blocks q d n y i) :=
    h _ (hx i) _ (hy i) _ (hz i) (congrArg (fun t => blocks q d n t i) he)
  choose a ha using hh
  refine ⟨(blocks q d n).symm a,(blocks q d n).injective ?_⟩
  change blocks q d n x - blocks q d n y =
    blocks q d n ((blocks q d n).symm a) + blocks q d n ((blocks q d n).symm a)
  rw [Equiv.apply_symm_apply]
  exact funext ha

lemma copies_density (d : ℕ) (A : Finset (Space q n)) :
    density (copies d A) = density A ^ d := by
  rw [density_eq,density_eq,copies,card_map,Fintype.card_piFinset,card_space,card_space,
    prod_const,card_univ,Fintype.card_fin,Nat.mul_comm d n,pow_mul,div_pow]
  push_cast; rfl

def Thin (q : ℕ) [NeZero q] := ∃ a : ℝ, 0 < a ∧ a < 1 ∧
  ∀ n, ∀ A : Finset (Space q n), Safe A → density A ≤ a^n

lemma improve {R C : ℝ} (hr : 0 < R) (hu : R < 1) (hd : 0 < d)
    (h : ∀ r, ∀ A : Finset (Space q (d*r)), Safe A → density A ≤ C*R^r) :
    Thin q := by
  let a := R^((d:ℝ)⁻¹)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,Real.rpow_lt_one hr.le hu (by positivity),fun n A hs => ?_⟩
  apply le_of_pow_le_pow_left₀ hd.ne' (pow_nonneg ha.le n)
  rw [← pow_mul,Nat.mul_comm n d,pow_mul,show a^d = R from Real.rpow_inv_natCast_pow hr.le hd.ne']
  by_contra! hn
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt C ((one_lt_div (pow_pos hr n)).mpr hn)
  rw [div_pow,lt_div_iff₀ (by positivity),← pow_mul,← pow_mul] at hl
  have h' : ∀ b k, k = d*b → ∀ B : Finset (Space q k), Safe B → density B ≤ C*R^b :=
    fun b _ e => e.symm ▸ h b
  have a₁ := h' (n*l) _ (show d*l*n = d*(n*l) by ac_rfl) _ (hs.copies (d*l))
  rw [copies_density] at a₁
  exact hl.not_ge a₁

lemma density_two (n : ℕ) (A : Finset (Space 2 n)) (h : Safe A) :
    density A ≤ (1/2:ℝ)^n := by
  have hz (x : Space 2 n) : x+x = 0 := by
    funext i
    exact (show ∀ a : ZMod 2, a + a = 0 by decide) (x i)
  have hc : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨z,e⟩ := h x hx y hy x hx ((hz x).trans (hz y).symm)
    exact sub_eq_zero.mp (e.trans (hz z))
  rw [density_eq,card_space,div_pow,one_pow,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

lemma thin_two : Thin 2 := ⟨1/2,by norm_num,by norm_num,density_two⟩

end
end Shannon.Dyad
