module

public import Corners.Binary.Counts

/-! # Encoding the row and column projections -/

public section
noncomputable section
namespace Corners.Binary
open Coding Finset
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {n m : ℕ} {C : A → ℕ}
    {u : Fin (m*n) → A}

lemma realize (hc : ∑ a, C a = m) (n : ℕ) :
    ∃ u : Fin (m*n) → A, ∀ a, (hist u a).val = n * C a := by
  let e : Fin (m*n) ≃ Σ a, Fin (n*C a) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma,← mul_sum,hc,mul_comm])
  refine ⟨fun i => (e i).1,fun a => ?_⟩
  let f : Fin (n*C a) → {i // (e i).1 = a} :=
    fun j => ⟨e.symm ⟨a,j⟩, by simp⟩
  have h : Function.Bijective f := by
    constructor
    · intro i j he
      simpa [f] using congrArg Subtype.val he
    · rintro ⟨i,rfl⟩
      exact ⟨(e i).2,Subtype.ext (e.symm_apply_apply i)⟩
  exact (Fintype.card_congr (Equiv.ofBijective f h)).symm.trans (Fintype.card_fin _)

lemma fixed_prod (hu : ∀ a, (hist u a).val = n * C a) (v : ↥(words u)) (f : A → ℕ) :
    ∏ i, f (v.val i) = (∏ a, f a ^ C a)^n := by
  rw [prod_hist,← prod_pow]
  refine prod_congr rfl fun a _ => ?_
  rw [same v,hu, mul_comm, pow_mul]

lemma many (hc : ∑ a, C a = m) (hn : 0 < n) (hu : ∀ a, (hist u a).val = n * C a) :
    (m^m)^n ≤ (m*n+1)^Fintype.card A * (words u).card * (∏ a, C a ^ C a)^n := by
  have h := lower u
  have t : ∏ i, C (u i) = (∏ a, C a ^ C a)^n :=
    fixed_prod hu ⟨u,by simp [words]⟩ C
  simp_rw [hu,← mul_sum,hc,mul_pow,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,t] at h
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hn (m*n))
  rw [← pow_mul,← mul_assoc,← mul_assoc]
  convert h using 1
  ring

lemma project (hu : ∀ a, (hist u a).val = n * C a)
    (g : A → B) (w : B → ℕ) (hw : ∀ b, 0 < w b)
    (h : (∑ b, w b)^m ≤ 4^m * ∏ a, w (g a) ^ C a) :
    ∃ x : ↥(words u) → (Fin (m*n) × Fin 2 → ZMod 2),
      ∀ v t, x v = x t → g ∘ v.val = g ∘ t.val := by
  let S := (words u).image fun v => g ∘ v
  let W := ∏ a, w (g a) ^ C a
  have e : S.card * W^n ≤ (4^(m*n)) * W^n := by
    calc
      _ = ∑ v ∈ S, ∏ i, w (v i) := by
        rw [← smul_eq_mul, ← sum_const]
        apply sum_congr rfl
        intro v hv
        obtain ⟨t,ht,rfl⟩ := mem_image.mp hv
        exact (fixed_prod hu ⟨t,ht⟩ (w ∘ g)).symm
      _ ≤ ∑ v : Fin (m*n) → B, ∏ i, w (v i) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = (∑ b, w b)^(m*n) := (sum_words w).symm
      _ ≤ _ := by rw [pow_mul,pow_mul,← mul_pow]; exact Nat.pow_le_pow_left h _
  have hp : 0 < W := Finset.prod_pos fun a _ => pow_pos (hw _) _
  obtain ⟨f⟩ : Nonempty (↥S ↪ (Fin (m*n) × Fin 2 → ZMod 2)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
        ZMod.card,mul_comm (m*n),pow_mul]
      exact Nat.le_of_mul_le_mul_right e (pow_pos hp _))
  exact ⟨fun v => f ⟨g ∘ v.val,mem_image_of_mem _ v.property⟩,
    fun _ _ he => congrArg Subtype.val (f.injective he)⟩

end Corners.Binary
