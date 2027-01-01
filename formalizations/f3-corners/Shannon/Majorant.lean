module

public import Shannon.Grid

@[expose] public section

/-!
# Propagating errors in moments

If two averaging rules differ on x^i y^j by at most ε R^(i+j), then
their difference on a polynomial is controlled by the absolute sum
of the coefficients weighted by R^(i+j). We use the dual formulation
below so that products can be estimated without expanding them.
-/

namespace Shannon.TernaryCorner
open Finset
noncomputable section

abbrev Point := ℝ × ℝ
abbrev FieldFn := Point → ℝ
abbrev Test := FieldFn →ₗ[ℝ] ℝ
def power (i j : ℕ) (p : Point) := p.1^i * p.2^j
def ρ : ℝ := 3/2
theorem rho_pos : 0 < ρ := by norm_num [ρ]
theorem rho_one : 1 ≤ ρ := by norm_num [ρ]

def Tested (L : Test) (M : ℝ) := ∀ i j, |L (power i j)| ≤ M * ρ^(i+j)

structure Major (f : FieldFn) (a : ℝ) : Prop where
  nn : 0 ≤ a
  test : ∀ (L : Test) (M : ℝ), 0 ≤ M → Tested L M → |L f| ≤ M*a

namespace Major
variable {f g : FieldFn} {a b : ℝ}

theorem point (h : Major f a) (p : Point) (hx : |p.1| ≤ 1) (hy : |p.2| ≤ 1) :
    |f p| ≤ a := by
  let L : Test := {toFun u := u p, map_add' := by intros; rfl, map_smul' := by intros; rfl}
  suffices Tested L 1 by simpa [L] using h.test L 1 zero_le_one this
  intro i j
  change |p.1^i * p.2^j| ≤ _
  rw [abs_mul,abs_pow,abs_pow,one_mul]
  apply le_trans _ (one_le_pow₀ rho_one)
  simpa only [one_mul] using mul_le_mul (pow_le_one₀ (abs_nonneg _) hx : |p.1|^i ≤ 1)
    (pow_le_one₀ (abs_nonneg _) hy : |p.2|^j ≤ 1) (by positivity) zero_le_one

theorem mono (h : Major f a) (l : a ≤ b) : Major f b :=
  ⟨h.nn.trans l,fun L M p u => (h.test L M p u).trans (mul_le_mul_of_nonneg_left l p)⟩

theorem mon (i j) : Major (power i j) (ρ^(i+j)) :=
  ⟨pow_nonneg rho_pos.le _,fun _ _ _ t => t i j⟩

theorem x : Major Prod.fst ρ := by simpa [show power 1 0 = Prod.fst by ext; simp [power]] using mon 1 0
theorem y : Major Prod.snd ρ := by simpa [show power 0 1 = Prod.snd by ext; simp [power]] using mon 0 1

theorem const (c : ℝ) : Major (fun _ => c) |c| := by
  refine ⟨abs_nonneg _,fun L M h t => ?_⟩
  rw [show (fun _ : Point => c) = c • power 0 0 by ext; simp [power],
    map_smul,smul_eq_mul, abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (by simpa using t 0 0) (abs_nonneg _)

theorem add (h : Major f a) (k : Major g b) : Major (fun p => f p + g p) (a+b) := by
  refine ⟨add_nonneg h.nn k.nn,fun L M p t => ?_⟩
  change |L (f+g)| ≤ _
  rw [map_add,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (h.test L M p t) (k.test L M p t))

theorem sub (h : Major f a) (k : Major g b) : Major (fun p => f p - g p) (a+b) := by
  refine ⟨add_nonneg h.nn k.nn,fun L M p t => ?_⟩
  change |L (f-g)| ≤ _
  rw [map_sub,mul_add]
  exact (abs_sub _ _).trans (add_le_add (h.test L M p t) (k.test L M p t))

theorem mul (h : Major f a) (k : Major g b) : Major (fun p => f p * g p) (a*b) := by
  refine ⟨mul_nonneg h.nn k.nn,fun L M p t => ?_⟩
  rw [← mul_assoc]
  apply k.test (L.comp (LinearMap.mulLeft ℝ f)) (M*a) (mul_nonneg p h.nn)
  intro i j
  rw [mul_right_comm]
  apply h.test (L.comp (LinearMap.mulRight ℝ (power i j))) _
    (mul_nonneg p (pow_nonneg rho_pos.le _))
  intro u v
  change |L (power u v * power i j)| ≤ _
  rw [show power u v * power i j = power (i+u) (j+v) by ext; simp [power,pow_add]; ring,
    mul_assoc, ← pow_add,show i+j+(u+v) = i+u+(j+v) by omega]
  exact t _ _

theorem pow (h : Major f a) (n : ℕ) : Major (fun p => f p^n) (a^n) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simp only [pow_succ]; exact ih.mul h

variable {I : Type}

theorem sum {v : I → FieldFn} {u : I → ℝ} (s : Finset I) (h : ∀ i ∈ s, Major (v i) (u i)) :
    Major (fun p => ∑ i ∈ s, v i p) (∑ i ∈ s, u i) := by
  refine ⟨sum_nonneg fun i hi => (h i hi).nn,fun L M p t => ?_⟩
  rw [show (fun p => ∑ i ∈ s, v i p) = ∑ i ∈ s, v i by ext; simp,
      map_sum,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => (h i hi).test L M p t)

theorem prod {v : I → FieldFn} {u : I → ℝ} (s : Finset I) (h : ∀ i ∈ s, Major (v i) (u i)) :
    Major (fun p => ∏ i ∈ s, v i p) (∏ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

end Major

end
end Shannon.TernaryCorner
