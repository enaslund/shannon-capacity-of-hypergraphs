module

public import Corners.Transfer.Fourier
public import Corners.Torus

/-! # A displacement works for every accepted color triple -/

@[expose] public section
noncomputable section
namespace Corners.Transfer
open Finset ZMod
open scoped Classical BigOperators

lemma finite_spectrum {ε : ℝ} (he : 0 < ε) :
    ∃ (N : ℕ) (ρ : ℝ), 0 < ρ ∧ ∀ {m : ℕ} [NeZero m] (c : ZMod m → ℝ), (∀ x, |c x| ≤ 1) →
      ∃ z : Fin N → UnitAddCircle, ∀ t : ℤ, (∀ j, ‖t • z j‖ < ρ) →
        ∀ r, ‖coeff c r * (stdAddChar ((t : ZMod m)*r) - 1)‖ ≤ ε := by
  have hc : Continuous (fun x : UnitAddCircle => (AddCircle.toCircle x : ℂ)) := by fun_prop
  obtain ⟨ρ,hρ,hk⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε he
  refine ⟨⌈1/(ε/2)^2⌉₊,ρ,hρ,?_⟩
  intro m _ c hb
  let S := univ.filter fun r => ε/2 < ‖coeff c r‖
  have hn : (S.card:ℝ) * (ε/2)^2 ≤ 1 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (energy hb)
    apply le_trans _ (sum_le_univ_sum_of_nonneg (s := S) fun r => sq_nonneg ‖coeff c r‖)
    exact sum_le_sum fun r hr => pow_le_pow_left₀ (by positivity) (show ε/2 < ‖coeff c r‖ from (mem_filter.mp hr).2).le _
  obtain ⟨e⟩ : Nonempty (↥S ↪ Fin ⌈1/(ε/2)^2⌉₊) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe,Fintype.card_fin,← Nat.cast_le (α := ℝ)]
    exact ((le_div_iff₀ (by positivity)).mpr hn).trans (Nat.le_ceil _))
  let z (r : ↥S) := ZMod.toAddCircle r.val
  refine ⟨Function.extend e z (fun _ => 0), fun t ht r => ?_⟩
  rw [norm_mul]
  by_cases h : ε/2 < ‖coeff c r‖
  · have hf : ‖coeff c r‖ ≤ 1 := by
      have hv := (single_le_sum (f := fun k => ‖coeff c k‖^2) (fun _ _ => sq_nonneg _)
        (mem_univ r)).trans (energy hb)
      nlinarith
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) hf)
    have hr := ht (e ⟨r,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    rw [e.injective.extend_apply] at hr
    change ‖t • ZMod.toAddCircle r‖ < ρ at hr
    rw [← map_zsmul,zsmul_eq_mul] at hr
    have hu := hk (x := ZMod.toAddCircle ((t : ZMod m)*r)) (by simpa using hr)
    rw [dist_eq_norm,AddCircle.toCircle_zero,Circle.coe_one] at hu
    exact hu.le
  have hh : ‖stdAddChar ((t : ZMod m)*r : ZMod m) - 1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,stdAddChar_apply,Circle.norm_coe]; norm_num
  exact (mul_le_mul (not_lt.mp h) hh (norm_nonneg _) (by positivity)).trans_eq (by ring)

structure Test (A G : Type) where
  left : G → A
  right : G → A
  third : G → A
  allow : A → A → A → Prop

variable {A : Type} {m : ℕ} [NeZero m]

def Test.ok {G : Type} (P : Test A G) (x y z : G) := P.allow (P.left x) (P.right y) (P.third z)

def score (P : Test A (ZMod m)) (t : ZMod m) : ℝ :=
  𝔼 x, 𝔼 y, if P.ok x y (x+y-t) then 1 else 0

def flag (P : Prop) : ℝ := if P then 1 else 0
lemma flag_bound (P : Prop) : |flag P| ≤ 1 := by unfold flag; split <;> simp

variable [Fintype A]

lemma split_score (P : Test A (ZMod m)) (t : ZMod m) :
    score P t = ∑ a, ∑ b, triples (fun x => flag (a = P.left x))
      (fun y => flag (b = P.right y)) (fun z => flag (P.allow a b (P.third z))) t := by
  simp only [score,triples,← expect_sum_comm]
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  rw [sum_eq_single_of_mem (P.left x) (mem_univ _) (fun a _ ha => by simp [flag,ha]),
    sum_eq_single_of_mem (P.right y) (mem_univ _) (fun b _ hb => by simp [flag,hb])]
  simp [flag,Test.ok]
  rfl

theorem controls (A : Type) [Fintype A] [Nonempty A] {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (ρ : ℝ), 0 < ρ ∧ ∀ {m : ℕ} [NeZero m] (P : Test A (ZMod m)),
      ∃ z : A × A × Fin N → UnitAddCircle, ∀ t : ℤ,
        (∀ j, ‖t • z j‖ < ρ) → score P 0 ≤ score P t + η := by
  let ε := η / (2*(Fintype.card A:ℝ)^2)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨N,ρ,hρ,hs⟩ := finite_spectrum he
  refine ⟨N,ρ,hρ,?_⟩
  intro m _ P
  choose z hz using fun a b => hs (fun x => flag (P.allow a b (P.third x))) (fun _ => flag_bound _)
  refine ⟨fun j => z j.1 j.2.1 j.2.2,fun t ht => ?_⟩
  rw [split_score,split_score]
  have H : η = ∑ _a : A, ∑ _b : A, 2*ε := by
    simp [ε]
    field_simp
  conv_rhs => rhs; rw [H]
  rw [← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun b _ => stable he (fun _ => flag_bound _)
    (fun _ => flag_bound _) (hz a b t fun j => ht (a,b,j))

end Corners.Transfer
