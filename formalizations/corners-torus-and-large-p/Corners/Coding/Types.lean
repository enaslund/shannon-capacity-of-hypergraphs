module

public import Corners.Coding.Pack

/-!
# Common empirical distributions

There are only polynomially many histograms. Maximizing their total
trial weight avoids rounding and continuity arguments for entropy.
-/

@[expose] public section
noncomputable section
namespace Corners.Coding
open Filter Topology Finset
open scoped Classical

variable {A : Type} [Fintype A] {n : ℕ}

def hist (u : Fin n → A) (a : A) : Fin (n+1) :=
  ⟨Fintype.card {i // u i = a},Nat.lt_succ_of_le
    ((Fintype.card_subtype_le _).trans (Fintype.card_fin _).le)⟩

lemma hist_prod {M : Type} [CommMonoid M] {x y : Fin n → A}
    (e : hist x = hist y) (f : A → M) : ∏ i, f (x i) = ∏ i, f (y i) := by
  rw [← Fintype.prod_fiberwise' x, ← Fintype.prod_fiberwise' y f]
  apply prod_congr rfl
  intro a _
  simp only [prod_const,card_univ]
  exact congrArg (f a ^ ·) (congrArg Fin.val (congrFun e a))

lemma hist_sum {M : Type} [AddCommMonoid M] {x y : Fin n → A}
    (e : hist x = hist y) (f : A → M) : ∑ i, f (x i) = ∑ i, f (y i) := by
  rw [← Fintype.sum_fiberwise' x, ← Fintype.sum_fiberwise' y f]
  apply sum_congr rfl
  intro a _
  simp only [sum_const,card_univ]
  exact congrArg (· • f a) (congrArg Fin.val (congrFun e a))

lemma large_type (w : A → ℝ) (hw : 0 < ∑ a, w a) (n : ℕ) :
    ∃ (s : Finset (Fin n → A)) (u : s), (∀ v : s, hist v.val = hist u.val) ∧
      (∑ a, w a)^n ≤ (n+1:ℝ) ^ Fintype.card A * (s.card * ∏ i, w (u.val i)) := by
  let S (h : A → Fin (n+1)) := univ.filter fun v => hist v = h
  let W := fun v : Fin n → A => ∏ i, w (v i)
  obtain ⟨h,_,hh⟩ := exists_max_image univ (fun h => ∑ v ∈ S h, W v) univ_nonempty
  have k : (∑ a, w a)^n ≤ (n+1:ℝ)^Fintype.card A * ∑ v ∈ S h, W v := by
    calc
      _ = ∑ v, W v := by
        have e := Fintype.prod_sum (fun (_ : Fin n) (a : A) => w a)
        simpa [W] using e
      _ = ∑ h, ∑ v ∈ S h, W v := (sum_fiberwise univ hist W).symm
      _ ≤ ∑ _h : A → Fin (n+1), ∑ v ∈ S h, W v := sum_le_sum hh
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]; push_cast; rfl
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr (show S h ≠ ∅ from fun e =>
    (pow_pos hw n).not_ge (by simpa [e] using k))
  have he {v} (hv : v ∈ S h) : hist v = hist u :=
    (mem_filter.mp hv).2.trans (mem_filter.mp hu).2.symm
  refine ⟨S h,⟨u,hu⟩,fun v => he v.2,k.trans_eq ?_⟩
  congr 1
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hv => hist_prod (he hv) w

/-- Exponential growth dominates a fixed polynomial loss. -/
lemma drop_polynomial {x y C : ℝ} (hy : 0 < y) (k : ℕ)
    (h : ∀ n : ℕ, 0 < n → x^n ≤ C * (n+1:ℝ)^k * y^n) : x ≤ y := by
  by_contra! e
  have hu := (one_lt_div hy).mpr e
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt k hu).const_mul (C * (x/y))
  obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop 2).and
    (ht.eventually (gt_mem_nhds (by simp : C * (x/y) * 0 < 1)))).exists
  obtain _|n := n
  · omega
  change C * (x/y) * (↑(n+1)^k / (x/y)^(n+1)) < 1 at hs
  have hg := hy.trans e
  rw [pow_succ,div_pow] at hs
  push_cast at hs
  field_simp at hs
  exact (h n (by omega)).not_gt (by linarith)

end Corners.Coding
