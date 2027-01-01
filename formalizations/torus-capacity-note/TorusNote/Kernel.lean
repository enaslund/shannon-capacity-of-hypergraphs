module

public import TorusNote.Regular

@[expose] public section

/-!
## Positive averaging kernels

A finite cover of the character torus bounds the mass of a triangular
bump at zero uniformly in the cyclic group. Normalizing gives a bounded
regular family of weights with mean one.
-/

noncomputable section
namespace TorusNote.Model
open Finset Filter Metric
open scoped BigOperators Classical

variable {D : Model} {s : Finset D.Freq} {r : ℝ}

def proj (s : Finset D.Freq) (i : ℕ) : D.G i →+ (s → UnitAddCircle) where
  toFun x χ := χ.val i x
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

lemma near_iff (hr : 0 < r) {i : ℕ} {x : D.G i} :
    Near s r x ↔ ‖proj s i x‖ < r := by
  rw [pi_norm_lt_iff hr]
  exact ⟨fun h χ => h _ χ.property,fun h χ hχ => h ⟨χ,hχ⟩⟩

def bump (s : Finset D.Freq) (r : ℝ) : D.Signal :=
  fun i x => max (1-‖proj s i x‖/r) 0

lemma bump_mem (s : Finset D.Freq) (hr : 0 < r) : UnitRange (bump s r) :=
  fun _ _ => ⟨le_max_right _ _,max_le
    (sub_le_self _ (div_nonneg (norm_nonneg _) hr.le)) zero_le_one⟩

lemma bump_support (hr : 0 < r) {i : ℕ} {x : D.G i} (h : 0 < bump s r i x) :
    Near s r x := by
  rw [near_iff hr,← div_lt_one hr,← sub_pos]
  exact (lt_max_iff.mp h).resolve_right (lt_irrefl _)

lemma bump_reg (s : Finset D.Freq) (hr : 0 < r) : Regular (bump s r) := by
  intro ε hε
  refine ⟨s,ε*r,mul_pos hε hr,fun i x y h => ?_⟩
  rw [near_iff (mul_pos hε hr), map_sub] at h
  apply (abs_max_sub_max_le_abs _ _ _).trans_lt
  rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos hr,abs_sub_comm]
  exact (div_lt_iff₀ hr).mpr ((abs_norm_sub_norm_le _ _).trans_lt h)

lemma bump_mass (s : Finset D.Freq) (hr : 0 < r) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i, 1 ≤ M * (𝔼 x, bump s r i x) := by
  obtain ⟨t,ht⟩ := (isCompact_univ (X := s → UnitAddCircle)).elim_finite_subcover
    (fun y => ball y (r/4)) (fun _ => isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,mem_ball_self (by positivity)⟩)
  have hne : t.Nonempty := by
    obtain ⟨y,hy,_⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ 0))
    exact ⟨y,hy⟩
  have hcard : 1 ≤ (t.card : ℝ) := by exact_mod_cast (card_pos.mpr hne)
  refine ⟨2*t.card,by linarith,fun i => ?_⟩
  have choose_y (y : s → UnitAddCircle) : ∃ a : D.G i,
      ∀ x, proj s i x ∈ ball y (r/4) → proj s i a ∈ ball y (r/4) := by
    by_cases h : ∃ a, proj s i a ∈ ball y (r/4)
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,fun _ _ => ha⟩
    exact ⟨0,fun x hx => (h ⟨x,hx⟩).elim⟩
  choose a ha using choose_y
  have hb (x : D.G i) : 1/2 ≤ ∑ y ∈ t, bump s r i (x-a y) := by
    obtain ⟨y,hy,hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (proj s i x)))
    have hl := (dist_triangle_right (proj s i x) (proj s i (a y)) y).trans_lt
      (add_lt_add (mem_ball.mp hx) (mem_ball.mp (ha y x hx)))
    apply le_trans _ (single_le_sum (f := fun j => bump s r i (x-a j))
      (fun _ _ => (bump_mem s hr _ _).1) hy)
    apply le_max_of_le_left
    rw [map_sub,← dist_eq_norm]
    have hv : dist (proj s i x) (proj s i (a y)) / r ≤ 1/2 :=
      (div_le_iff₀ hr).mpr (by linarith)
    linarith
  have shift (y) : (𝔼 x, bump s r i (x-a y)) = 𝔼 x, bump s r i x :=
    Fintype.expect_equiv (Equiv.subRight (a y)) _ _ fun _ => rfl
  have hh := expect_le_expect (s := univ) (fun x _ => hb x)
  rw [expect_const univ_nonempty,expect_sum_comm] at hh
  simp only [shift,sum_const,nsmul_eq_mul] at hh
  linarith

structure Kernel (D : Model) where
  K : D.Signal
  M : ℝ
  one_le : 1 ≤ M
  reg : Regular K
  values : ∀ i x, K i x ∈ Set.Icc 0 M
  mean : ∀ i, (𝔼 x, K i x) = 1

lemma Kernel.bound (W : Kernel D) : BoundedBy W.K W.M := by
  intro i x
  rw [abs_of_nonneg (W.values i x).1]
  exact (W.values i x).2

theorem kernel (s : Finset D.Freq) (hr : 0 < r) :
    ∃ W : Kernel D, ∀ i x, 0 < W.K i x → Near s r x := by
  obtain ⟨M,hM,hb⟩ := bump_mass s hr
  have hp := zero_lt_one.trans_le hM
  let v (i : ℕ) := (𝔼 x, bump s r i x)
  have hv (i : ℕ) : 0 < v i := pos_of_mul_pos_right (zero_lt_one.trans_le (hb i)) hp.le
  have hm (i : ℕ) : (v i)⁻¹ ≤ M := (inv_le_iff_one_le_mul₀ (hv i)).mpr (hb i)
  let w : D.Signal := fun i _ => (v i)⁻¹
  have hh : Regular w := regular_const D _
  have hk (i) (x : D.G i) : 0 ≤ w i x := (inv_pos.mpr (hv i)).le
  have hreg : Regular (w*bump s r) :=
    hh.mul (bump_reg s hr) hp (fun i x => (abs_of_nonneg (hk i x)).trans_le (hm i))
      (fun i x => ((bump_mem s hr).bound i x).trans hM)
  have hval (i) (x : D.G i) : w i x*bump s r i x ∈ Set.Icc 0 M :=
    ⟨mul_nonneg (hk i x) (bump_mem s hr i x).1,
     (mul_le_mul (hm i) (bump_mem s hr i x).2 (bump_mem s hr i x).1 hp.le).trans_eq
       (mul_one _)⟩
  have hav (i) : (𝔼 x, w i x*bump s r i x) = 1 := by
    unfold w
    rw [← mul_expect]
    exact inv_mul_cancel₀ (hv i).ne'
  refine ⟨⟨_,M,hM,hreg,hval,hav⟩,fun i x hx => ?_⟩
  exact bump_support hr (pos_of_mul_pos_right hx (hk i x))

end TorusNote.Model
