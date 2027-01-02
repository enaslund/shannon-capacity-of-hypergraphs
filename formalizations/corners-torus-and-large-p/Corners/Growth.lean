module

public import Corners.Definitions
public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Positivity

/-! # Product bounds and limits in a fixed characteristic -/

public section
noncomputable section
namespace Corners
open Filter Topology

/-- Fekete's lemma in multiplicative form. -/
theorem rate_limit {a : ℕ → ℝ} {M : ℝ} (ha : ∀ n, 0 < a n)
    (hsub : ∀ m n, a m * a n ≤ a (m+n))
    (hM : 1 ≤ M) (hub : ∀ n, 0 < n → a n ≤ M^n) :
    Tendsto (fun n : ℕ => a n ^ (n⁻¹ : ℝ)) atTop
      (𝓝 (sSup {x | ∃ n : ℕ, 0 < n ∧ x = a n ^ (n⁻¹ : ℝ)})) := by
  let u (n : ℕ) := -Real.log (a n)
  have h : Subadditive u := by
    intro m n
    have hb := Real.log_le_log (mul_pos (ha m) (ha n)) (hsub m n)
    rw [Real.log_mul (ha m).ne' (ha n).ne'] at hb
    simpa only [u, ← neg_add, neg_le_neg_iff]
  have lb : BddBelow (Set.range fun n : ℕ => u n / n) := by
    refine ⟨-Real.log M, ?_⟩
    rintro _ ⟨n,rfl⟩
    change -Real.log M ≤ -Real.log (a n) / n
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using Real.log_nonneg hM
    have hlog := Real.log_le_log (ha n) (hub n hn)
    rw [Real.log_pow] at hlog
    rwa [le_div_iff₀ (by positivity), neg_mul, neg_le_neg_iff, mul_comm]
  let b := Real.exp (-h.lim)
  have heq (n : ℕ) : a n ^ (n⁻¹ : ℝ) = Real.exp (-(u n / n)) := by
    rw [Real.rpow_def_of_pos (ha n)]
    simp [u, div_eq_mul_inv]
  have ht : Tendsto (fun n : ℕ => a n ^ (n⁻¹ : ℝ)) atTop (𝓝 b) := by
    simp_rw [heq]
    exact (h.tendsto_lim lb).neg.rexp
  let S := {x | ∃ n : ℕ, 0 < n ∧ x = a n ^ (n⁻¹ : ℝ)}
  have ub : ∀ x ∈ S, x ≤ b := by
    rintro _ ⟨n,hn,rfl⟩
    rw [heq]
    exact Real.exp_le_exp.mpr (neg_le_neg (h.lim_le_div lb hn.ne'))
  have hsup : sSup S = b :=
    le_antisymm (csSup_le ⟨_,1,by decide,rfl⟩ ub) (le_of_tendsto ht (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact le_csSup (s := S) ⟨b,ub⟩ ⟨n,hn,rfl⟩))
  rwa [hsup]

variable {p m n : ℕ} {ι : Type}

/-- The labels on a word must agree on the three incident pairs of roles. -/
@[expose] def Code {G : Type} [Add G] (x y : ι → G) : Prop :=
  ∀ i j k, x i = x k → y i = y j → x j + y j = x k + y k → i = j ∧ i = k

lemma coding {s : Finset (Space p n × Space p n)}
    (hs : IsCornerFree (s : Set (Space p n × Space p n))) :
    Code (fun i : s => i.val.1) (fun i : s => i.val.2) := by
  rintro ⟨⟨x,y⟩,h⟩ ⟨⟨u,w⟩,h'⟩ ⟨⟨z,v⟩,h''⟩
  dsimp
  rintro rfl rfl he
  have ex : x = u := hs ⟨h,h'',h',he.symm⟩
  subst u
  have ey := add_left_cancel he
  subst v
  exact ⟨rfl,rfl⟩

variable [NeZero p]

theorem card_space (p n : ℕ) [NeZero p] : Fintype.card (Space p n) = p^n := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma sizesBound (p n : ℕ) [NeZero p] :
    (p^2)^n ∈ upperBounds {k | ∃ s : Finset (Space p n × Space p n),
      IsCornerFree (s : Set (Space p n × Space p n)) ∧ k = s.card} := by
  rintro _ ⟨s,_,rfl⟩
  have h := Finset.card_le_univ s
  rw [Fintype.card_prod, card_space, ← sq, ← pow_mul, mul_comm, pow_mul] at h
  exact h

theorem one_le_r (p n : ℕ) [NeZero p] : 1 ≤ r p n := by
  apply le_csSup ⟨_,sizesBound p n⟩
  exact ⟨{(0,0)}, by simp, by simp⟩

theorem r_spec (p n : ℕ) [NeZero p] :
    ∃ s : Finset (Space p n × Space p n),
      IsCornerFree (s : Set (Space p n × Space p n)) ∧ r p n = s.card :=
  Nat.sSup_mem (s := {k | ∃ s : Finset (Space p n × Space p n),
    IsCornerFree (s : Set (Space p n × Space p n)) ∧ k = s.card}) ⟨0,∅,by simp,rfl⟩
    ⟨_,sizesBound p n⟩

theorem r_upper (p n : ℕ) [NeZero p] : r p n ≤ (p^2)^n :=
  sizesBound p n (r_spec p n)

lemma le_groupR {G : Type*} [AddCommGroup G] [Fintype G] {s : Finset (G × G)}
    (hs : IsCornerFree (s : Set (G × G))) : s.card ≤ groupR G := by
  refine le_csSup (s := {k | ∃ u : Finset (G × G), IsCornerFree (u : Set (G × G)) ∧ k = u.card})
    ⟨Fintype.card (G × G),?_⟩ ⟨s,hs,rfl⟩
  rintro _ ⟨u,_,rfl⟩
  exact Finset.card_le_univ _

theorem Code.card_group {G : Type} [AddCommGroup G] [Fintype G] [Fintype ι] {x y : ι → G} (h : Code x y) :
    Fintype.card ι ≤ groupR G := by
  classical
  let e (i : ι) := (x i, y i)
  have hi : Function.Injective e := by
    intro i j he
    exact (h i j j (congrArg Prod.fst he) (congrArg Prod.snd he) rfl).1
  have hf : IsCornerFree (Set.range e) := by
    rintro _ _ _ _ ⟨⟨i,hi'⟩,⟨k,hk⟩,⟨j,hj⟩,he⟩
    simp only [e, Prod.mk.injEq] at hi' hk hj
    have hij := h i j k (hi'.1.trans hk.1.symm) (hi'.2.trans hj.2.symm)
      (by rw [hj.1,hj.2,hk.1,hk.2,he])
    exact hi'.1.symm.trans ((congrArg x hij.1).trans hj.1)
  have hb := le_groupR (s := Finset.univ.image e) (by simpa using hf)
  rwa [Finset.card_image_of_injective _ hi, Finset.card_univ] at hb

theorem Code.card_le [Fintype ι] {x y : ι → Space p n} (h : Code x y) :
    Fintype.card ι ≤ r p n := h.card_group

theorem r_mul (p m n : ℕ) [NeZero p] : r p m * r p n ≤ r p (m+n) := by
  obtain ⟨s,hs,hc⟩ := r_spec p m
  obtain ⟨t,ht,hd⟩ := r_spec p n
  rw [hc,hd,← Fintype.card_coe,← Fintype.card_coe,← Fintype.card_prod]
  apply Code.card_le (x := fun i : s × t => Fin.append i.1.val.1 i.2.val.1)
    (y := fun i : s × t => Fin.append i.1.val.2 i.2.val.2)
  intro i j k hx hy he
  have l {a b : Space p m} {c d : Space p n} (h : Fin.append a c = Fin.append b d) :
      a = b := funext fun x => by simpa using congrFun h (Fin.castAdd n x)
  have r' {a b : Space p m} {c d : Space p n} (h : Fin.append a c = Fin.append b d) :
      c = d := funext fun x => by simpa using congrFun h (Fin.natAdd m x)
  have hu := coding hs i.1 j.1 k.1 (l hx) (l hy)
    (funext fun x => by simpa using congrFun he (Fin.castAdd n x))
  have hv := coding ht i.2 j.2 k.2 (r' hx) (r' hy)
    (funext fun x => by simpa using congrFun he (Fin.natAdd m x))
  exact ⟨Prod.ext hu.1 hv.1, Prod.ext hu.2 hv.2⟩

theorem growth (p : ℕ) [NeZero p] :
    Tendsto (fun n : ℕ => (r p n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (theta p)) :=
  rate_limit (M := (p:ℝ)^2)
    (fun n => by exact_mod_cast show 0 < r p n from one_le_r p n)
    (fun m n => by exact_mod_cast r_mul p m n)
    (by exact_mod_cast Nat.one_le_pow 2 p (NeZero.pos p))
    (fun n _ => by exact_mod_cast r_upper p n)

theorem theta_le (p : ℕ) [NeZero p] : theta p ≤ (p:ℝ)^2 := by
  apply le_of_tendsto (growth p)
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [Real.rpow_inv_natCast_pow (by positivity) hn.ne']
  exact_mod_cast r_upper p n

theorem one_le_theta (p : ℕ) [NeZero p] : 1 ≤ theta p := by
  apply ge_of_tendsto (growth p)
  filter_upwards with n
  exact Real.one_le_rpow (by exact_mod_cast one_le_r p n) (by positivity)

theorem theta_pos (p : ℕ) [NeZero p] : 0 < theta p := zero_lt_one.trans_le (one_le_theta p)

theorem r_le_pow (p n : ℕ) [NeZero p] (hn : 0 < n) : (r p n : ℝ) ≤ theta p ^ n := by
  have b : BddAbove {x | ∃ k : ℕ, 0 < k ∧ x = (r p k : ℝ) ^ (k⁻¹ : ℝ)} := by
    refine ⟨(p : ℝ)^2, ?_⟩
    rintro _ ⟨k,hk,rfl⟩
    apply le_of_pow_le_pow_left₀ hk.ne' (by positivity)
    rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne']
    exact_mod_cast r_upper p k
  have h := pow_le_pow_left₀ (by positivity) (le_csSup b ⟨n,hn,rfl⟩) n
  rwa [Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at h

end Corners
