module

public import Shannon.ActiveSplit
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section

/-!
# Probabilities of binary tests and averaging valuations
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
variable {T : Graph}
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {β γ : Type}

def ind (P : Prop) := if P then (1:ℝ) else 0

lemma ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> simp [ind,h]

lemma ind_not (P : Prop) : ind (¬P) = 1 - ind P := by
  by_cases h : P <;> simp [ind,h]

lemma mean_nonneg [Fintype γ] (f : γ → ℝ) (h : ∀ i, 0 ≤ f i) : 0 ≤ 𝔼 i, f i :=
  Finset.expect_nonneg fun i _ => h i

lemma mean_le [Fintype γ] {f g : γ → ℝ} (h : ∀ i, f i ≤ g i) :
    𝔼 i, f i ≤ 𝔼 i, g i := Finset.expect_le_expect fun i _ => h i

lemma mean_eq [Fintype γ] {f g : γ → ℝ} (h : ∀ i, f i = g i) :
    𝔼 i, f i = 𝔼 i, g i := Finset.expect_congr rfl fun i _ => h i

lemma price_mean [Fintype γ] [Nonempty γ] [Fintype β] [Nonempty β]
    (V : Global T) (M : Model β) (W : γ → β → ℝ) (hW : ∀ i j, 0 ≤ W i j) :
    M.price V (fun j => 𝔼 i, W i j) ≤ 𝔼 i, M.price V (W i) := by
  have hc : 0 < (Fintype.card γ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hc
  rw [← M.scale V _ hc.le,Fintype.card_mul_expect]
  simp_rw [Fintype.card_mul_expect]
  exact price_sum _ _ _ _ hW

lemma three_means {δ : Type} [Fintype δ] [Nonempty δ] [Fintype γ] [Nonempty γ] [Fintype β] [Nonempty β]
    (V : Global T) (M : Model β) (W : γ → γ → δ → β → ℝ)
    (hW : ∀ a b c i, 0 ≤ W a b c i) {v : β → ℝ}
    (hv : ∀ i, v i ≤ 𝔼 a, 𝔼 b, 𝔼 c, W a b c i) :
    M.price V v ≤ 𝔼 a, 𝔼 b, 𝔼 c, M.price V (W a b c) := by
  have h (a b : γ) (i : β) := mean_nonneg (fun c => W a b c i) (fun _ => hW _ _ _ _)
  have g (a : γ) (i : β) := mean_nonneg (fun b => 𝔼 c, W a b c i) (fun _ => h _ _ _)
  refine (M.mono V (fun i => mean_nonneg _ (fun _ => g _ _)) hv).trans ?_
  refine (price_mean V M (fun a i => 𝔼 b, 𝔼 c, W a b c i) g).trans (mean_le fun a => ?_)
  refine (price_mean V M (fun b i => 𝔼 c, W a b c i) (h a)).trans (mean_le fun b => ?_)
  exact price_mean _ _ _ (hW a b)

variable {E : Type} [AddCommGroup E] [Module F E]

lemma mass_mean [Fintype γ] (w : β → ℝ) (L : β → Flag E) (s : Finset β)
    (P : γ → Flag E → Prop) {p : ℝ} (hp : ∀ i ∈ s, 𝔼 a, ind (P a (L i)) = p) :
    𝔼 a, ∑ i ∈ keep L s (P a), w i = p * ∑ i ∈ s, w i := by
  simp only [keep,Finset.sum_filter]
  rw [Finset.expect_sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← hp i hi, Finset.expect_mul]
  apply mean_eq
  intro a
  by_cases ha : P a (L i) <;> simp [ind, ha]

lemma mass_three {δ : Type} [Fintype δ] [Fintype γ] (w : β → ℝ) (L : β → Flag E) (s : Finset β)
    (P : γ → γ → δ → Flag E → Prop) {p : ℝ}
    (hp : ∀ i ∈ s, 𝔼 a, 𝔼 b, 𝔼 c, ind (P a b c (L i)) = p) :
    𝔼 a, 𝔼 b, 𝔼 c, ∑ i ∈ keep L s (P a b c), w i = p * ∑ i ∈ s, w i := by
  simp only [keep,Finset.sum_filter]
  simp_rw [Finset.expect_sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← hp i hi]
  simp_rw [Finset.expect_mul]
  refine mean_eq fun a => mean_eq fun b => mean_eq fun c => ?_
  by_cases h : P a b c (L i) <;> simp [ind,h]

variable [Finite E]

lemma prob_miss {D : Space E} {d : ℕ} (hd : Module.finrank F D = d) :
    𝔼 a : Form E, ind (¬ hit a D) = 1/2^d := by
  let r (f : Form E) := f.comp D.subtype
  let N (h : Form D) := ∑ f : Form E, if r f = h then (1:ℝ) else 0
  have same (h : Form D) : N 0 = N h := by
    obtain ⟨g,hg⟩ := h.exists_extend
    refine Fintype.sum_equiv (Equiv.addRight g) _ _ fun f => ?_
    change (if r f = 0 then (1:ℝ) else 0) = if r (f+g) = h then 1 else 0
    have e : r (f+g) = r f + h := by rw [← hg]; rfl
    simp [e]
  have card : Fintype.card (D →ₗ[F] F) = 2^d := by
    rw [Module.card_eq_pow_finrank (K := F), Module.finrank_linearMap,
      Module.finrank_self,hd]
    rw [Nat.mul_one, show Fintype.card F = 2 from ZMod.card 2]
  have total : 2^d * N 0 = (Fintype.card (Form E) : ℝ) := by
    calc
      _ = ∑ _ : D →ₗ[F] F, N 0 := by simp [card]
      _ = ∑ h : D →ₗ[F] F, N h := Finset.sum_congr rfl fun h _ => same h
      _ = _ := by unfold N; rw [Finset.sum_comm]; simp
  have iff (a : Form E) : ¬ hit a D ↔ r a = 0 := by
    constructor
    · intro h; exact LinearMap.ext fun x => miss h x.property
    · intro h g; apply g; intro x hx; exact DFunLike.congr_fun h ⟨x,hx⟩
  simp_rw [ind,iff,Finset.expect_eq_sum_div_card,Finset.card_univ]
  change N 0 / (Fintype.card (Form E) : ℝ) = _
  have hc : 0 < (Fintype.card (Form E) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  field_simp
  rw [mul_comm,total]

lemma prob_hit {D : Space E} {d : ℕ} (hd : Module.finrank F D = d) :
    𝔼 a : Form E, ind (hit a D) = 1 - 1/2^d := by
  have h := prob_miss hd
  simp_rw [ind_not,Finset.expect_sub_distrib,Fintype.expect_const] at h
  linarith

lemma prob_core {X : Flag E} {d : ℕ} (hd : Dims d X) :
    𝔼 a : Form E, 𝔼 b : Form E, ind (Core a b X) = (1/2^d)^2/2 := by
  let f (a : Form E) := ind (¬ hit a X.1)
  let g (b : Form E) := ind (¬ hit b X.1) - ind (¬ hit b X.2)
  have eq (a b : Form E) : ind (Core a b X) = f a * g (a+b) := by
    by_cases ha : hit a X.1
    · simp [f,ind,Core,ha]
    have hb : ¬hit b X.1 ↔ ¬hit (a+b) X.1 := by
      refine ⟨add_miss ha,fun h => ?_⟩
      simpa only [← add_assoc,double,zero_add] using add_miss ha h
    by_cases h : hit (a+b) X.1
    · simp [f,g,Core,ind,ha,hb,h,h.mono hd.1]
    by_cases h' : hit (a+b) X.2 <;> simp [f,g,Core,ind,ha,hb,h,h']
  have eq' (a : Form E) : (𝔼 b, ind (Core a b X)) = 𝔼 c, f a * g c :=
    Fintype.expect_equiv (Equiv.addLeft a) _ _ (eq a)
  simp_rw [eq']
  rw [← Fintype.expect_mul_expect]
  unfold f g
  rw [Finset.expect_sub_distrib,prob_miss hd.2.1,prob_miss hd.2.2,pow_succ]
  ring

end Shannon.Layer.Active

