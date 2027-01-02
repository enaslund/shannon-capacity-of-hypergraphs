module

public import F5Four.Law

/-! # Averages on the plane hyperplane

Any seven columns of the eight scaled plane points are independent
and uniform. We use this with one or two distinguished sites and a
product over the other sites.
-/

@[expose] public section
noncomputable section
namespace Shannon.Four
open Finset

def avg {ι : Type} [Fintype ι] (f : ι → ℝ) := (∑ x, f x) / size ι

section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma avg_mono {f g : ι → ℝ} (e : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => e x) (Nat.cast_nonneg _)

lemma avg_nn {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

lemma avg_mul (c : ℝ) (f : ι → ℝ) : avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

lemma avg_mul' (f : ι → ℝ) (c : ℝ) : avg (fun x => f x * c) = avg f * c := by
  simp only [avg, ← sum_mul, div_mul_eq_mul_div, mul_div_assoc]

omit [Fintype κ] in
lemma avg_sum (s : Finset κ) (f : κ → ι → ℝ) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  unfold avg
  rw [sum_comm, sum_div]

lemma avg_equiv (e : ι → κ) (he : Function.Bijective e) (f : ι → ℝ) (g : κ → ℝ)
    (h : ∀ x, f x = g (e x)) : avg f = avg g := by
  rw [avg, avg, Fintype.sum_bijective e he f g h]
  rw [size, size, ((Fintype.bijective_iff_injective_and_card e).mp he).2]

lemma avg_prod (f : ι × κ → ℝ) : avg f = avg fun x => avg fun y => f (x, y) := by
  simp only [avg, size, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

lemma avg_const [Nonempty ι] (c : ℝ) : avg (fun _ : ι => c) = c := by
  rw [avg, sum_const, nsmul_eq_mul, card_univ, mul_comm]
  exact mul_div_cancel_right₀ _ (size_pos ι).ne'

lemma avg_columns [DecidableEq ι] (f : ι → κ → ℝ) :
    (avg fun u : ι → κ => ∏ i, f i (u i)) = ∏ i, avg (f i) := by
  simp only [avg, size, Fintype.card_fun, Nat.cast_pow, ← Fintype.prod_sum,
    prod_div_distrib, prod_const, card_univ]

end

abbrev Full := Site → Plane

def fill (k : Site) (x : Y × Plane) : Full :=
  fun i => sim (scale i) (extendY x.1 i + if k = i then x.2 else 0)

lemma fill_bijective (k : Site) : Function.Bijective (fill k) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro p q h
    have e (i : Site) : extendY p.1 i + (if k = i then p.2 else 0) =
        extendY q.1 i + (if k = i then q.2 else 0) :=
      (sim_perm _ (scale_ne i)).1 (congrFun h i)
    have z := sum_congr (s₁ := univ) rfl fun i _ => e i
    simp only [sum_add_distrib, sumY, zero_add, sum_ite_eq, mem_univ, ite_true] at z
    apply Prod.ext _ z
    exact extendY_inj (funext fun i => add_right_cancel (by rw [← e i, z] :
      extendY p.1 i + (if k = i then q.2 else 0) =
      extendY q.1 i + (if k = i then q.2 else 0)))
  · norm_num [Full, Y, Site, Plane, F, ZMod.card, Fintype.card_fun]

def Apart (k : Site) (f : Full → ℝ) :=
  ∀ u v, (∀ i, i ≠ k → u i = v i) → f u = f v

lemma drop_check {k : Site} (f : Full → ℝ) (h : Apart k f) :
    avg (fun y : Y => f (planeAt y)) = avg f := by
  have q := avg_equiv (fill k) (fill_bijective k)
    (fun p => f (planeAt p.1)) f (fun x => h _ _ (by
      intro i hi
      simp [planeAt, fill, Ne.symm hi]))
  rw [avg_prod] at q
  simpa only [avg_const] using q

private def exchange (i : Site) (p : Plane × Full) : Plane × Full :=
  (p.2 i, Function.update p.2 i p.1)

private lemma independent (i : Site) (g : Plane → Full → ℝ) (h : ∀ a, Apart i (g a)) :
    (avg fun u => g (u i) u) = avg fun a => avg (g a) := by
  have t : Function.Involutive (exchange i) := by
    intro p
    simp [exchange]
  have e := avg_equiv (exchange i) t.bijective (fun p => g (p.2 i) p.2)
    (fun p => g p.1 p.2) (fun p => h _ _ _ (by
      intro j hj; simp [exchange, hj]))
  simp only [avg_prod (ι := Plane) (κ := Full), avg_const] at e
  exact e

def rest (R : Tags) (i : Site) (v : Plane) := eta (idx R i) false 0 v

lemma rest_nn (R : Tags) (i : Site) (v : Plane) : 0 ≤ rest R i v := eta_nn _ _ _ _

lemma rest_off {R : Tags} {i : Site} (h : R i = 0) (v : Plane) : rest R i v = 1 := by
  rw [rest, idx, h, mul_zero, eta_zero]

def base (p : ℝ) (R : Tags) (u : Full) := ∏ i, rest R i (u i) ^ p
def moment (p : ℝ) (j : F) := avg fun v => eta j false 0 v ^ p
def spread (p : ℝ) (R : Tags) := ∏ i, moment p (idx R i)

lemma avg_base (p : ℝ) (R : Tags) : avg (base p R) = spread p R :=
  avg_columns (fun i v => rest R i v ^ p)

private lemma base_apart (p : ℝ) (R : Tags) (k : Site) (h : R k = 0) :
    Apart k (base p R) := by
  intro u v e
  unfold base
  refine prod_congr rfl fun i _ => ?_
  by_cases a : i = k
  · subst i; rw [rest_off h, rest_off h]
  rw [e i a]

private lemma spare {R : Tags} {i j : Site} (h : (supp R).card ≤ 3) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ R k = 0 := by
  have g : #(insert i (insert j (supp R))) < Fintype.card Site := by
    have c := card_insert_le j (supp R)
    have d := card_insert_le i (insert j (supp R))
    rw [show Fintype.card Site = 8 by simp [Site]]
    omega
  obtain ⟨k, hk⟩ := exists_mem_notMem_of_card_lt_card
    (g.trans_eq card_univ.symm) |>.imp fun k h => h.2
  exact ⟨k, by simpa [supp] using hk⟩

lemma avg_one (p : ℝ) {i : Site} {R : Tags} (hi : R i = 0) (h : (supp R).card ≤ 3)
    (g : Plane → ℝ) :
    (avg fun y => g (planeAt y i) * base p R (planeAt y)) = avg g * spread p R := by
  obtain ⟨k, ki, _, h0⟩ := spare (i := i) (j := i) h
  rw [drop_check (fun t => g (t i) * base p R t) (k := k) (fun u v e => by
      simp only [e i ki.symm, base_apart p R k h0 u v e]),
    independent i (fun a t => g a * base p R t) (fun a u v e => by
      simp only [base_apart p R i hi u v e])]
  simp only [avg_mul, avg_base, avg_mul']

lemma avg_two (p : ℝ) {i j : Site} {R : Tags} (hi : R i = 0) (hj : R j = 0) (hij : i ≠ j)
    (h : (supp R).card ≤ 3) (g : Plane → Plane → ℝ) :
    (avg fun y => g (planeAt y i) (planeAt y j) * base p R (planeAt y)) =
      (avg fun a => avg (g a)) * spread p R := by
  obtain ⟨k, ki, kj, h0⟩ := spare (i := i) (j := j) h
  rw [drop_check (fun t => g (t i) (t j) * base p R t) (k := k) (fun u v e => by
      simp only [e i ki.symm, e j kj.symm, base_apart p R k h0 u v e]),
    independent i (fun a t => g a (t j) * base p R t) (fun a u v e => by
      simp only [e j hij.symm, base_apart p R i hi u v e])]
  have q a := independent j (fun b t => g a b * base p R t) (fun b u v e => by
    simp only [base_apart p R j hj u v e])
  simp only [q, avg_mul, avg_base, avg_mul']

end Shannon.Four
