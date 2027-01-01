module

public import Capflower.Gain
public import Capflower.Upper

@[expose] public section

/-!
# Strict comparison at every finite length

Keep k of the free parabola coordinates as a prefix. The improved
comparison with a full zero fiber gives a fixed factor below one.
Concatenating k copies ensures there are enough free coordinates,
even for an input of length one.
-/

noncomputable section
namespace Shannon
open Tensor Target Target.Seven
open scoped Fin.CommRing
local notation "Θ" => capacity

namespace Capflower.Gain

variable {k m : ℕ} {ι : Type}

private abbrev rest (k m : ℕ) := Signed.product (power m) (power (k+m))

private def lift (w : ι → Prefix (k+m)) (p : Prefix k) (i : ι × Prefix m) :
    (rest k m).val.Letter :=
  (i.2, fun t => w i.1 t + (Fin.append p i.2 t)^2)

private lemma reads {w : ι → Prefix (k+m)} (hw : IsCode CF w) :
    Independent (rest k m) (lift w) := by
  rintro x y z ⟨i,p⟩ ⟨j,q⟩ ⟨l,r⟩ h ⟨a,b⟩
  have first : ∀ t, C3 (Fin.append x p t) (Fin.append y q t) (Fin.append z r t) := by
    intro t
    refine Fin.addCases (fun u => ?_) (fun u => ?_) t
    · simpa only [Fin.append_left] using (show C3 (x u) (y u) (z u) from congrFun h u)
    · simpa only [Fin.append_right] using (show C3 (p u) (q u) (r u) from a u)
  have aux : ∀ x y z i j l : Fin 3, C3 x y z → C3 (i+x^2) (j+y^2) (l+z^2) →
      CF i j l ∧ (i = j → j = l → x = y ∧ y = z) := by
    unfold CF C3
    decide +kernel
  have H (t) := aux _ _ _ (w i t) (w j t) (w l t) (first t) (b t)
  obtain ⟨rfl,rfl⟩ := hw i j l (fun t => (H t).1)
  have E (t) := (H t).2 rfl rfl
  have left (u : Fin k) : x u = y u ∧ y u = z u := by
    simpa only [Fin.append_left] using E (u.castAdd m)
  have right (u : Fin m) : p u = q u ∧ q u = r u := by
    simpa only [Fin.append_right] using E (u.natAdd k)
  exact ⟨funext fun u => (left u).1, funext fun u => (left u).2,
    Prod.ext rfl (funext fun u => (right u).1), Prod.ext rfl (funext fun u => (right u).2)⟩

variable [Fintype ι]

/-- Restoring the zero fiber contributes d times the full value of the remaining factors. -/
private lemma factor (V : Global cap) (hk : 0 < k)
    {d : ℝ} (hd : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 < a+b → 0 < c →
      a+b+d*c ≤ K V a b c)
    [Nonempty ι] {w : ι → Prefix (k+m)} (hw : IsCode CF w) :
    ((3:ℝ)^k-1) * Θ C3^k * (3^(k+m) * Fintype.card ι) ≤
    3^k * (Θ C3^k-d) * (Θ C3^2)^(k+m) := by
  have h := bound V (rest k m) (lift w) hk (fun _ => one_mul _) (reads hw) hd
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    V.multiply (power m) (power (k+m)) (rest k m) rfl] at h
  push_cast at h
  have h0 : 0 < Θ C3 := zero_lt_one.trans_le (one_le_capacity C3_diag)
  have hp : 0 ≤ Θ C3^k - d := nonneg_of_mul_nonneg_left
    (le_trans (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity)) h)
    (mul_pos (V.pos _) (V.pos _))
  have H := h.trans (mul_le_mul_of_nonneg_left (mul_le_mul (power_bound V m) (power_bound V (k+m))
    (V.pos _).le (by positivity)) hp)
  have e := mul_le_mul_of_nonneg_left H (show 0 ≤ 3^k * Θ C3^k by positivity)
  rw [← pow_mul, Nat.mul_comm 2, pow_mul]
  simp only [pow_add] at e ⊢
  linarith only [e]

end Capflower.Gain

open Capflower

/-- A common factor below one works for the parabolic lift of every
finite capflower code, independently of its length. -/
theorem capflower_finite :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ {n : ℕ}, 0 < n → ∀ {ι : Type} [Fintype ι]
      {w : ι → Fin n → Fin 3}, IsCode CF w →
        3^n * (Fintype.card ι : ℝ) ≤ r * (Θ C3 ^ 2)^n := by
  have hg : 0 < Θ C3 := zero_lt_one.trans_le (one_le_capacity C3_diag)
  by_cases he : 3 * Θ CF < Θ C3 ^ 2
  · let r := 3 * Θ CF / Θ C3 ^ 2
    have hr : 0 < r := div_pos (mul_pos (by norm_num)
      (zero_lt_one.trans_le (one_le_capacity CF_diag))) (by positivity)
    have h1 : r < 1 := (div_lt_one (by positivity)).mpr he
    refine ⟨r,hr,h1,?_⟩
    intro n hn ι _ w hw
    calc
      _ ≤ 3^n * Θ CF^n := mul_le_mul_of_nonneg_left (hw.card_le_capacity_pow CF_diag hn) (by positivity)
      _ = r^n * (Θ C3^2)^n := by rw [← mul_pow,← mul_pow,div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_of_le_one hr.le h1.le hn)
        (by positivity)
  -- In the remaining case Γ < 3, so choose k with (Γ/3)^k below the slope.
  have h3 : Θ C3 < 3 := by nlinarith [capflower_lt_capset]
  obtain ⟨V⟩ := global_exists cap
  obtain ⟨d,hd,e⟩ := Gain.slope V
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (lt_min hd zero_lt_one)
    ((div_lt_one (by norm_num : (0:ℝ) < 3)).mpr h3)
  rw [div_pow,lt_min_iff] at hk
  have hk₀ : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hk
  -- For any length N ≥ k the fraction of Γ^(2N) used by the lift is at most B/A.
  let A := ((3:ℝ)^k-1) * Θ C3^k
  let B := (3:ℝ)^k * (Θ C3^k-d)
  have ha : 0 < A :=
    mul_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) hk₀.ne')) (by positivity)
  have hb : B < A := by
    unfold A B
    linarith only [(div_lt_iff₀ (by positivity)).mp hk.1]
  obtain ⟨t,ht,ht'⟩ := exists_between (max_lt zero_lt_one ((div_lt_one ha).mpr hb))
  rw [max_lt_iff, div_lt_iff₀ ha] at ht
  let r := t ^ (k : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos ht.1 _
  refine ⟨r,hr,Real.rpow_lt_one ht.1.le ht' (by positivity),?_⟩
  intro n hn ι _ w hw
  cases isEmpty_or_nonempty ι with
  | inl h => simp [Fintype.card_eq_zero, mul_nonneg hr.le (pow_nonneg (sq_nonneg _) n)]
  | inr h =>
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right k hn)
    obtain ⟨v,hv⟩ := hw.concatenate hm.le
    have H : A * (3^(k+m) * (Fintype.card (Fin k → ι) : ℝ)) ≤ B * (Θ C3^2)^(k+m) :=
      Gain.factor V hk₀ e hv
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,← hm,Nat.mul_comm k n,pow_mul,pow_mul,
      ← mul_pow] at H
    apply le_of_pow_le_pow_left₀ hk₀.ne' (by positivity)
    rw [mul_pow r,show r^k = t from Real.rpow_inv_natCast_pow ht.1.le hk₀.ne']
    apply le_of_mul_le_mul_left _ ha
    refine H.trans ?_
    rw [← mul_assoc, mul_comm A]
    exact mul_le_mul_of_nonneg_right ht.2.le (by positivity)

/-- In particular each finite code rate satisfies a strict inequality. -/
theorem capflower_rate {x : ℝ} (hx : x ∈ rates CF) : 3 * x < Θ C3 ^ 2 := by
  obtain ⟨n,hn,ι,f,w,hw,rfl⟩ := hx
  obtain ⟨r,_,hr,h⟩ := capflower_finite
  have hg : 0 < Θ C3 := zero_lt_one.trans_le (one_le_capacity C3_diag)
  apply lt_of_pow_lt_pow_left₀ n (sq_nonneg _)
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hn.ne']
  exact (h hn hw).trans_lt (mul_lt_of_lt_one_left (by positivity) hr)

end Shannon
