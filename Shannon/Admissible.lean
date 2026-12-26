module

public import Shannon.Capacity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact admissible capacity by the square construction

A word has weight p at each zero and 1-p at each positive letter. Dropping
coordinates can only increase the best total weight: first fix the zero
pattern there by averaging. Thus a length n inner code can be used on the
positive positions of *each* length n outer word. With the two choices
at a zero of the inner word this gives the exact finite inequality
F(2n,p) ≥ F(n,p²) F(n,2p/(1+p)), where F denotes the best total weight.

We work directly with codes witnessing lower bounds rather than maxima.
-/

namespace Shannon.Admissible

open Finset Real

abbrev Letter := Fin 4
abbrev Word (n : ℕ) := Fin n → Letter

variable {n : ℕ} {p : ℝ} {ι κ : Type}

noncomputable def wt (p : ℝ) (a : Letter) : ℝ := if a = 0 then p else 1 - p

noncomputable def mass (p : ℝ) (w : Word n) : ℝ := ∏ c, wt p (w c)

theorem mass_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (w : Word n) : 0 ≤ mass p w := by
  apply prod_nonneg
  intro c _
  unfold wt
  split <;> linarith

/-- For coordinates outside s, only the zero pattern is retained. -/
def AgreesOff (w : ι → Word n) (s : Finset (Fin n)) (J : Finset ι) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, ∀ c ∉ s, w i c = 0 ↔ w j c = 0

theorem prune [Fintype ι] (hp : 0 ≤ p) (hp' : p ≤ 1) (w : ι → Word n)
    (s : Finset (Fin n)) :
    ∃ J : Finset ι, AgreesOff w s J ∧
      (∑ i, mass p (w i)) ≤ ∑ i ∈ J, ∏ c ∈ s, wt p (w i c) := by
  classical
  rw [← compl_compl s]
  generalize sᶜ = t
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨univ, ?_, ?_⟩
    · simp [AgreesOff]
    · simp [mass]
  | insert a t ha ih =>
    let u := (insert a t)ᶜ
    have hau : a ∉ u := by simp [u]
    have he : tᶜ = insert a u := by
      ext c
      by_cases h : c = a <;> simp [u,h,ha]
    obtain ⟨J,hJ,h⟩ := ih
    let f := fun i => ∏ c ∈ u, wt p (w i c)
    let Z := J.filter (fun i => w i a = 0)
    let P := J.filter (fun i => w i a ≠ 0)
    have avg : (∑ i, mass p (w i)) ≤ p * ∑ i ∈ Z, f i + (1-p) * ∑ i ∈ P, f i := by
      refine h.trans_eq ?_
      simp only [he, prod_insert hau, wt, ite_mul]
      rw [sum_ite, ← mul_sum, ← mul_sum]
      rfl
    have prev {i j : ι} (hi : i ∈ J) (hj : j ∈ J) {c} (hc : c ∉ u) (hne : c ≠ a) :
        w i c = 0 ↔ w j c = 0 := hJ i hi j hj c (by rwa [he, mem_insert, or_iff_right hne])
    rcases le_total (∑ i ∈ Z, f i) (∑ i ∈ P, f i) with hzp | hpz
    · refine ⟨P, ?_, avg.trans ?_⟩
      · intro i hi j hj c hc
        obtain ⟨iJ, hia⟩ := mem_filter.mp hi
        obtain ⟨jJ, hja⟩ := mem_filter.mp hj
        by_cases hca : c = a
        · simp [hca, hia, hja]
        exact prev iJ jJ hc hca
      · change _ ≤ ∑ i ∈ P, f i
        linarith [mul_le_mul_of_nonneg_left hzp hp]
    · refine ⟨Z, ?_, avg.trans ?_⟩
      · intro i hi j hj c hc
        obtain ⟨iJ, hia⟩ := mem_filter.mp hi
        obtain ⟨jJ, hja⟩ := mem_filter.mp hj
        by_cases hca : c = a
        · simp [hca, hia, hja]
        exact prev iJ jJ hc hca
      · change _ ≤ ∑ i ∈ Z, f i
        linarith [mul_le_mul_of_nonneg_left hpz (sub_nonneg.mpr hp')]

/-- For a positive outer letter a and inner zero b, one has two choices. -/
def mult (a b : Letter) : ℕ := if a ≠ 0 ∧ b = 0 then 2 else 1

def cyc (a : Letter) : Letter := if a = 3 then 1 else a+1

def pair (a b : Letter) (r : ℕ) : Letter × Letter :=
  if a = 0 then (0,0)
  else if b = 0 then (if r = 0 then (0,a) else (cyc a,0))
  else if b = 1 then (cyc a,cyc (cyc a))
  else if b = 2 then (cyc (cyc a),cyc a)
  else (a,a)

def squareWeak (x y z : Letter × Letter) :=
  Ak 3 x.1 y.1 z.1 ∧ Ak 3 x.2 y.2 z.2

set_option maxHeartbeats 3000000 in
theorem project_outer : ∀ a b c u v w : Letter,
    ∀ (i : Fin (mult a u)) (j : Fin (mult b v)) (l : Fin (mult c w)),
    squareWeak (pair a u i) (pair b v j) (pair c w l) → Ak 3 a b c := by
  unfold squareWeak Ak
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem project_inner : ∀ a u v w : Letter, a ≠ 0 →
    ∀ (i : Fin (mult a u)) (j : Fin (mult a v)) (l : Fin (mult a w)),
    squareWeak (pair a u i) (pair a v j) (pair a w l) → Ak 3 u v w := by
  unfold squareWeak Ak
  decide +kernel

theorem project_choice : ∀ a u : Letter, ∀ i j l : Fin (mult a u),
    squareWeak (pair a u i) (pair a u j) (pair a u l) → i = j ∧ j = l := by
  unfold squareWeak Ak
  decide +kernel

def active (w : Word n) := univ.filter (fun c => w c ≠ 0)

abbrev Choices (x y : Word n) := (c : Fin n) → Fin (mult (x c) (y c))

def combine (x y : Word n) (z : Choices x y) (s : Fin (n * 2)) : Letter :=
  let ct := finProdFinEquiv.symm s
  let d := pair (x ct.1) (y ct.1) (z ct.1)
  if ct.2 = 0 then d.1 else d.2

theorem combine_at (u v : Word n) (r : Choices u v) (c : Fin n) (t : Fin 2) :
    combine u v r (finProdFinEquiv (c,t)) =
      if t = 0 then (pair (u c) (v c) (r c)).1 else (pair (u c) (v c) (r c)).2 := by
  unfold combine
  rw [Equiv.symm_apply_apply]

variable (x : ι → Word n) (y : κ → Word n) (J : ι → Finset κ)

abbrev Index := (i : ι) × (j : J i) × Choices (x i) (y j)

def encode (i : Index x y J) : Word (n * 2) :=
  combine (x i.1) (y i.2.1) i.2.2

theorem encode_isCode (hx : IsCode (Ak 3) x) (hy : IsCode (Ak 3) y)
    (hJ : ∀ i, AgreesOff y (active (x i)) (J i)) :
    IsCode (Ak 3) (encode x y J) := by
  rintro ⟨i,⟨u,r⟩⟩ ⟨j,⟨v,s⟩⟩ ⟨l,⟨w,t⟩⟩ h
  have hw : ∀ c, squareWeak (pair (x i c) (y u c) (r c))
      (pair (x j c) (y v c) (s c)) (pair (x l c) (y w c) (t c)) := by
    intro c
    constructor
    · simpa [encode, combine_at] using h (finProdFinEquiv (c,0))
    · simpa [encode, combine_at] using h (finProdFinEquiv (c,1))
  obtain ⟨rfl,rfl⟩ := hx i j l fun c => project_outer _ _ _ _ _ _ _ _ _ (hw c)
  have hw' : ∀ c, Ak 3 (y u c) (y v c) (y w c) := by
    intro c
    by_cases hc : x i c = 0
    · have ha : c ∉ active (x i) := by simp [active, hc]
      have huv := hJ i u u.property v v.property c ha
      have huw := hJ i u u.property w w.property c ha
      by_cases hu : y u c = 0
      · rw [hu, huv.mp hu, huw.mp hu]
        exact Ak_diag _ _
      exact .inr (.inl ⟨hu, huv.not.mp hu, huw.not.mp hu⟩)
    exact project_inner _ _ _ _ hc _ _ _ (hw c)
  have h' := hy u v w hw'
  have hu : u = v := Subtype.ext h'.1
  have hv : v = w := Subtype.ext h'.2
  subst v w
  have hz := fun c => project_choice _ _ (r c) (s c) (t c) (hw c)
  have hrs : r = s := funext fun c => (hz c).1
  have hst : s = t := funext fun c => (hz c).2
  subst s t
  exact ⟨rfl, rfl⟩

noncomputable def tilt (p : ℝ) := 2*p/(1+p)

theorem sum_mult (a b : Letter) (f : ℕ → ℝ) :
    (∑ i : Fin (mult a b), f i) = f 0 + (if a ≠ 0 ∧ b = 0 then f 1 else 0) := by
  let g := fun d : ℕ => ∑ i : Fin d, f i.val
  change g (mult a b) = _
  unfold mult
  split
  · exact Fin.sum_univ_two (fun i => f i.val)
  · rw [add_zero]
    exact Fin.sum_univ_one (fun i => f i.val)

theorem pair_mass (hp : 0 ≤ p) (a b : Letter) :
    (∑ r : Fin (mult a b), wt p (pair a b r).1 * wt p (pair a b r).2) =
      wt (p^2) a * (if a ≠ 0 then wt (tilt p) b else 1) := by
  have hd : 0 < 1+p := by linarith
  rw [sum_mult a b (fun r => wt p (pair a b r).1 * wt p (pair a b r).2)]
  fin_cases a <;> fin_cases b <;>
    norm_num [pair, cyc, wt, tilt] <;>
    field_simp <;> ring

theorem combine_mass (hp : 0 ≤ p) (u v : Word n) :
    (∑ r : Choices u v, mass p (combine u v r)) =
      mass (p^2) u * ∏ c ∈ active u, wt (tilt p) (v c) := by
  unfold active mass
  rw [prod_filter, ← prod_mul_distrib]
  simp_rw [← pair_mass hp]
  rw [Fintype.prod_sum]
  apply Fintype.sum_congr
  intro r
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  simp [Fin.prod_univ_two, combine_at]

theorem encode_mass [Fintype ι] [Fintype κ] (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hJ : ∀ i, (∑ j, mass (tilt p) (y j)) ≤
      ∑ j ∈ J i, ∏ c ∈ active (x i), wt (tilt p) (y j c)) :
    (∑ i, mass (p^2) (x i)) * (∑ j, mass (tilt p) (y j)) ≤
      ∑ k, mass p (encode x y J k) := by
  rw [sum_mul, Fintype.sum_sigma]
  apply sum_le_sum
  intro i _
  rw [Fintype.sum_sigma]
  simp only [encode, combine_mass hp, ← mul_sum]
  have ha : 0 ≤ mass (p^2) (x i) := by
    apply prod_nonneg
    intro c hc
    unfold wt
    split
    · exact sq_nonneg _
    · nlinarith
  apply mul_le_mul_of_nonneg_left _ ha
  have hi := hJ i
  rw [← Finset.sum_attach (J i)] at hi
  exact hi

def Achieves (n : ℕ) (p r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → Word n), IsCode (Ak 3) w ∧ r ≤ ∑ i, mass p (w i)

theorem Achieves.weaken {r s : ℝ} (hr : Achieves n p r) (h : s ≤ r) : Achieves n p s := by
  obtain ⟨ι,f,w,hw,h'⟩ := hr
  exact ⟨ι,f,w,hw,h.trans h'⟩

theorem tilt_mem (hp : 0 ≤ p) (hp' : p ≤ 1) : 0 ≤ tilt p ∧ tilt p ≤ 1 := by
  unfold tilt
  have hd : 0 < 1+p := by linarith
  exact ⟨by positivity, (div_le_iff₀ hd).mpr (by linarith)⟩

theorem square (hp : 0 ≤ p) (hp' : p ≤ 1) {r s : ℝ}
    (hr : 0 ≤ r) (A : Achieves n (p^2) r) (B : Achieves n (tilt p) s) :
    Achieves (n * 2) p (r*s) := by
  obtain ⟨ι,f,x,hx,hX⟩ := A
  obtain ⟨κ,g,y,hy,hY⟩ := B
  obtain ⟨hu,hv⟩ := tilt_mem hp hp'
  choose J hJ hM using fun i => prune hu hv y (active (x i))
  have h0 := sum_nonneg (s := univ) (fun j _ => mass_nonneg hu hv (y j))
  refine ⟨Index x y J, inferInstance, encode x y J, encode_isCode x y J hx hy hJ, ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left hY hr) ?_
  exact (mul_le_mul_of_nonneg_right hX h0).trans (encode_mass x y J hp hp' hM)

theorem singleton (n : ℕ) (p : ℝ) (a : Letter) : Achieves n p (wt p a ^ n) := by
  refine ⟨Fin 1, inferInstance, fun _ _ => a, ?_, ?_⟩
  · exact fun _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · simp [mass]

theorem trivial_rate {x : ℝ} (hx : 0 ≤ x) (h : x ≤ max p (1-p)) :
    Achieves n p (x ^ n) := by
  rcases le_max_iff.mp h with h | h
  · exact (singleton n p 0).weaken (pow_le_pow_left₀ hx (by simpa [wt] using h) _)
  · exact (singleton n p 1).weaken (pow_le_pow_left₀ hx (by simpa [wt] using h) _)

variable {d : ℝ}

/-- The average of 1+p at the two children is strictly smaller than
its value at the parent. Away from the endpoints, the relative drop
is at least d³/8. -/
theorem drift (hd : 0 < d) (hp : d ≤ p) (hp' : p ≤ 1 - d) :
    1 + p^2 + (1 + tilt p) ≤ 2 * (1 - d^3/8) * (1+p) := by
  have hp0 : 0 < p := hd.trans_le hp
  have hp1 : p ≤ 1 := by linarith
  have lower : d^3 ≤ p^2*(1-p) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hd.le hp 2) (by linarith) hd.le (sq_nonneg _)
  have upper := mul_le_mul_of_nonneg_left
    (show (1+p)^2 ≤ 4 by nlinarith) (show 0 ≤ d^3 by positivity)
  unfold tilt
  field_simp
  nlinarith

noncomputable def error (d : ℝ) (j : ℕ) := 2*d + (1-d^3/8)^j

theorem factor_nonneg (hd : 0 < d) (hd' : d ≤ 1/2) : 0 ≤ 1-d^3/8 := by
  have h := pow_le_pow_left₀ hd.le hd' 3
  linarith

theorem edge_rate (hd : 0 < d) (hd' : d ≤ 1/2) (hp : 0 ≤ p)
    (h : 1-d ≤ max p (1-p)) (j : ℕ) :
    Achieves n p (exp (-(error d j * (1+p))) ^ n) := by
  have he : 2*d ≤ error d j := le_add_of_nonneg_right (pow_nonneg (factor_nonneg hd hd') _)
  apply trivial_rate (exp_pos _).le
  refine le_trans ?_ h
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (error d j * (1+p)))
    (show 0 ≤ 1-d by linarith)
  have h2 := mul_le_mul_of_nonneg_right (show 2*d ≤ error d j * (1+p) by
    nlinarith) (show 0 ≤ 1-d by linarith)
  nlinarith

/-- For each d, every dyadic length has a code with this uniform estimate. -/
theorem amplify (hd : 0 < d) (hd' : d ≤ 1/2) (j : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Achieves (2^j) p (exp (-(error d j * (1+p))) ^ (2^j : ℕ)) := by
  induction j generalizing p with
  | zero =>
    apply trivial_rate (exp_pos _).le
    have h : 1/2 ≤ max p (1-p) := by
      rcases le_total p (1/2) with h|h
      · exact le_max_of_le_right (by linarith)
      · exact le_max_of_le_left h
    refine le_trans ?_ h
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h0 := add_one_le_exp (error d 0 * (1+p))
    simp only [error, pow_zero] at *
    nlinarith
  | succ j ih =>
    by_cases h : 1-d ≤ max p (1-p)
    · exact edge_rate hd hd' hp h _
    have hp0 : d ≤ p := by linarith [le_max_right p (1-p)]
    have hp1 : p ≤ 1-d := by linarith [le_max_left p (1-p)]
    have ha := ih (sq_nonneg p) (by nlinarith)
    have hb := ih (tilt_mem hp hp').1 (tilt_mem hp hp').2
    rw [pow_succ]
    apply (square hp hp' (by positivity) ha hb).weaken
    rw [Nat.mul_comm, pow_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [← exp_add, ← exp_nat_mul, exp_le_exp]
    have h0 : 0 ≤ error d j := by
      unfold error
      have hf := factor_nonneg hd hd'
      positivity
    have h1 := mul_le_mul_of_nonneg_left (drift hd hp0 hp1) h0
    have h2 : error d j * (1-d^3/8) ≤ error d (j+1) := by
      unfold error
      rw [pow_succ _ j]
      nlinarith [show 0 ≤ d^4 by positivity]
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1+p by linarith)
    norm_num
    linarith

theorem cast_code {k : ℕ} (hk : 3 ≤ k) {w : ι → Word n} (hw : IsCode (Ak 3) w) :
    IsCode (Ak k) (fun i c => Fin.castLE (Nat.succ_le_succ hk) (w i c)) := by
  intro i j l h
  apply hw i j l
  intro c
  have hzero (a : Letter) : Fin.castLE (Nat.succ_le_succ hk) a = 0 ↔ a = 0 := by
    rw [Fin.ext_iff, Fin.ext_iff (a := a)]
    rfl
  simpa [Ak, hzero] using h c

theorem half_le_capacity {x : ℝ} {k : ℕ} (hk : 3 ≤ k) (hn : 0 < n)
    (H : Achieves n (1 / 2) (x ^ n)) : 2 * x ≤ capacity (Ak k) := by
  obtain ⟨ι,f,w,hw,h⟩ := H
  have hcard := (cast_code hk hw).card_le_capacity_pow (Ak_diag _) hn
  have hw' : ∀ a : Letter, wt (1/2) a = 1/2 := by
    intro a
    unfold wt
    split <;> norm_num
  simp only [mass, hw', prod_const, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul] at h
  apply le_of_pow_le_pow_left₀ hn.ne' (le_trans zero_le_one (one_le_capacity (Ak_diag _)))
  rw [mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
  have he : (2:ℝ)^n * ((Fintype.card ι : ℝ) * (1/2)^n) = Fintype.card ι := by
    rw [mul_left_comm, ← mul_pow]
    norm_num
  rwa [he]

end Shannon.Admissible

namespace Shannon

open Admissible

/-- The exact unweighted admissible capacity, obtained from the square
construction and the injection into zero supports. -/
theorem capacity_Ak_eq_two (k : ℕ) (hk : 3 ≤ k) : capacity (Ak k) = 2 := by
  apply le_antisymm (capacity_Ak_le_two k)
  by_contra! h
  let d := (2 - capacity (Ak k)) / 12
  have hd : 0 < d := by unfold d; linarith
  have hd' : d ≤ 1/2 := by unfold d; linarith [one_le_capacity (Ak_diag k)]
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one hd
    (show 1 - d^3/8 < 1 by exact sub_lt_self _ (by positivity))
  have herr : Admissible.error d j < 3*d := by unfold Admissible.error; linarith
  have hbound := half_le_capacity hk (by positivity)
    (amplify hd hd' j (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have hlow := Real.add_one_le_exp (-(Admissible.error d j * (1+1/2)))
  unfold d at *
  linarith

theorem capacity_A3 : capacity (Ak 3) = 2 := capacity_Ak_eq_two 3 le_rfl

end Shannon
