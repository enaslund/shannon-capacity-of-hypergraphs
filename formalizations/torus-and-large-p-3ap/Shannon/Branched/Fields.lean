module

public import Shannon.Branched.Quadrature

@[expose] public section

/-! # Evaluating the six fields of an account -/

namespace Shannon.Probe.Bin
noncomputable section

lemma prim_mono (f : ℕ → ℕ) {a : ℕ} (ha : 0 < a) (n) :
    Monotone (prim f a n) := by
  let p (i r : ℕ) := a*a*acc f i + (r*(2*a-r)*f i+r*r*f (i+1))
  have h₁ (i : ℕ) {r s : ℕ} (h : r ≤ s) (hs : s ≤ a) : p i r ≤ p i s := by
    have h' : r*(2*a-r) ≤ s*(2*a-s) := by
      have h₂ : 0 ≤ ((s:ℤ)-r)*(2*(a:ℤ)-r-s) := mul_nonneg (by omega) (by omega)
      have hr : r ≤ 2*a := by omega
      have ht : s ≤ 2*a := by omega
      zify [hr,ht]
      linarith
    unfold p
    gcongr
  have h₂ (i : ℕ) : p i a = p (i+1) 0 := by
    simp [p,acc,show 2*a-a=a by omega, Nat.add_eq]
    ring
  have h₃ : Monotone (fun i => p i 0) :=
    monotone_nat_of_le_succ fun i => (h₁ i (Nat.zero_le a) le_rfl).trans_eq (h₂ i)
  have m : Monotone (fun x : ℕ => p (x/a) (x%a)) := by
    intro x y h
    rcases (show x/a ≤ y/a from Nat.div_le_div_right h).eq_or_lt with he|he
    · have hmod : x%a ≤ y%a := by
        have hx := Nat.mod_add_div x a
        have hy := Nat.mod_add_div y a
        rw [he] at hx
        omega
      change p (x/a) (x%a) ≤ p (y/a) (y%a)
      rw [he]
      exact h₁ _ hmod (Nat.mod_lt y ha).le
    apply (h₁ _ (Nat.mod_lt x ha).le le_rfl).trans
    rw [h₂]
    exact (h₃ he).trans (h₁ _ (Nat.zero_le _) (Nat.mod_lt y ha).le)
  exact fun _ _ h => m (min_le_min le_rfl h)

def form (w : ℕ → ℝ) (f : ℕ → ℕ) := ∑ j ∈ Finset.range 6, w j * f j

variable (w : ℕ → ℝ) (f g : ℕ → ℕ)

lemma form_add : form w (fun j => f j + g j) = form w f + form w g := by
  simp only [form,Nat.cast_add,mul_add,Finset.sum_add_distrib]

lemma form_sub (h : ∀ j, g j ≤ f j) :
    form w (fun j => f j - g j) = form w f - form w g := by
  simp only [form,Nat.cast_sub (h _),mul_sub,Finset.sum_sub_distrib]

lemma form_mul (a : ℕ) : form w (fun j => a * f j) = a * form w f := by
  simp only [form,Nat.cast_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma form_split (u v : ℕ) :
    form w (fun j => (if j ≤ 1 then u else 0) + if j == 0 then v else 0) =
      (w 0 + w 1)*u + w 0*v := by
  norm_num [form,Finset.sum_range_succ]
  ring

variable (Y : ℕ → ℕ → ℕ)
def nodes (i : ℕ) := form w (fun j => Y j i)

lemma form_acc (i : ℕ) : form w (fun j => acc (Y j) i) = sumTo (nodes w Y) i := by
  induction i with
  | zero => simp [acc,sumTo,form]
  | succ i ih =>
    simp only [acc,Nat.add_eq,form_add,sumTo,ih,nodes]

lemma form_prim {a : ℕ} (ha : 0 < a) (n x : ℕ) :
    let r := min (a*n) x
    form w (fun j => prim (Y j) a n x) =
      2*a^2*N * primitive (nodes w Y) (r/a) ((r%a:ℕ)/a : ℝ) := by
  let r := min (a*n) x
  have hr := Nat.mod_lt r ha
  have hn := Npos
  have hx : r%a ≤ 2*a := by omega
  change form w (fun j => a*a*acc (Y j) (r/a) +
      (r%a*(2*a-r%a)*Y j (r/a)+r%a*(r%a)*Y j (r/a+1))) =
    2*(a:ℝ)^2*N * primitive (nodes w Y) (r/a) ((r%a:ℕ)/a : ℝ)
  simp only [form_add,form_mul,form_acc,primitive,nodes]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hx,Nat.cast_mul,Nat.cast_mul]
  push_cast
  field_simp

lemma clamp_point {a : ℕ} (ha : 0 < a) (x : ℕ) :
    point (x/a) ((x%a:ℕ)/a : ℝ) = x / ((a:ℝ)*N) := by
  have he : (x%a:ℕ) + (a:ℝ)*(x/a:ℕ) = x := by exact_mod_cast Nat.mod_add_div x a
  unfold point
  have hn := Npos
  field_simp
  linarith

lemma partial_estimate {n a : ℕ} (ha : 0 < a) {v u : ℕ} (h : v ≤ u)
    {F : ℝ → ℝ} {k : ℝ} (hr : Regular k F) (hm : Monotone F)
    (hf : ∀ i ≤ n, nodes w Y i ≤ F (point i 0)) :
    let prim' (x) := form w (fun j => prim (Y j) a n x)
    let at' (x) := (min (a*n) x : ℕ) / ((a:ℝ)*N)
    prim' u - prim' v ≤ 2*a^2*N*((∫ t in at' v..at' u, F t)+error k) := by
  let x := min (a*n) v
  let y := min (a*n) u
  have hxy : x ≤ y := min_le_min le_rfl h
  have hy : y ≤ a*n := min_le_left _ _
  have ht (z : ℕ) : ((z%a:ℕ)/a : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast (Nat.mod_lt z ha).le)⟩
  have hj : y/a ≤ n := (Nat.div_le_div_right hy).trans_eq (Nat.mul_div_cancel_left n ha)
  have hc := hr.between hm hf (ht x) (ht y) (Nat.div_le_div_right hxy)
    (fun he => by
      have hx := Nat.mod_add_div x a
      have hy' := Nat.mod_add_div y a
      rw [he] at hx
      gcongr
      omega)
    hj (fun he => by
      have hx := Nat.mod_add_div y a
      rw [he] at hx
      rw [show y%a=0 by omega,Nat.cast_zero,zero_div])
  rw [clamp_point ha,clamp_point ha] at hc
  dsimp only
  rw [form_prim w Y ha,form_prim w Y ha,← mul_sub]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

end
end Shannon.Probe.Bin

