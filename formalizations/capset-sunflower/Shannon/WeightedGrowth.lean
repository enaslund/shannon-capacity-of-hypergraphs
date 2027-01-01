module

public import Shannon.Products
public import Shannon.Valuation
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Log capacity of a product of weighted alphabets

A word uses vᵢ letters from alphabet i. Its weight is the product of the
letter weights, and the mass of a code is the sum of its word weights.
For multiplicities m • v take the base-two logarithm of the code mass
and divide by m. The supremum of these rates is F(v).

Concatenation gives superadditivity. Grouping coordinates gives exact
scaling. Fixing the suffix of a codeword bounds the increment for one
new factor by the log of its total weight. These are the three hypotheses
of the slope argument in `Shannon.Valuation`.
-/

namespace Shannon.Tensor

open Slopes Finset Real

variable {ι : Type} [DecidableEq ι] [Fintype ι] (X : ι → Weighted)

/-- A family member can have vertices of zero mass. -/
def Positive := ∀ i, ∃ a, 0 < (X i).mass a

abbrev Word (v : ι → ℕ) := (i : ι) → Fin (v i) → (X i).Letter

/-- The suffixes of words in the second multiplicity vector may be fixed
without affecting independence of a fiber in the first. -/
structure Code (v : ι → ℕ) where
  Index : Type
  [finite : Fintype Index]
  word : Index → Word X v
  independent : ∀ r s t,
    (∀ i j, (X i).H (word r i j) (word s i j) (word t i j)) → r = s ∧ s = t

attribute [instance] Code.finite

noncomputable def weight {v : ι → ℕ} (w : Word X v) : ℝ :=
  ∏ i, ∏ j, ((X i).mass (w i j) : ℝ)

noncomputable def total (v : ι → ℕ) : ℝ :=
  ∏ i, (∑ a, ((X i).mass a : ℝ)) ^ v i

variable {X} {u v : ι → ℕ}

omit [DecidableEq ι] in
theorem weight_nonneg (w : Word X v) : 0 ≤ weight X w :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity

theorem sum_weight (v : ι → ℕ) : ∑ w : Word X v, weight X w = total X v := by
  unfold weight total
  rw [← Fintype.prod_sum (fun i (x : Fin (v i) → (X i).Letter) => ∏ j, ((X i).mass (x j) : ℝ))]
  apply prod_congr rfl
  intro i _
  rw [← Fintype.prod_sum (fun (_ : Fin (v i)) a => ((X i).mass a : ℝ))]
  simp

omit [DecidableEq ι] in
theorem total_smul (n : ℕ) (v : ι → ℕ) :
    total X (n • v) = (total X v) ^ n := by
  unfold total
  rw [← prod_pow]
  apply prod_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, mul_comm n, pow_mul]

omit [DecidableEq ι] in
theorem weight_split (w : Word X (u + v)) :
    weight X w =
      weight X (v := u) (fun i j => w i (Fin.castAdd (v i) j)) *
      weight X (v := v) (fun i j => w i (Fin.natAdd (u i) j)) := by
  unfold weight
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  exact Fin.prod_univ_add (fun j => ((X i).mass (w i j) : ℝ))

namespace Code

noncomputable def mass (C : Code X v) : ℝ := ∑ r, weight X (C.word r)

omit [DecidableEq ι] in
theorem mass_nonneg (C : Code X v) : 0 ≤ C.mass :=
  sum_nonneg fun _ _ => weight_nonneg _

omit [DecidableEq ι] [Fintype ι] in
theorem injective (C : Code X v) : Function.Injective C.word := by
  intro i j h
  exact (C.independent i j j (by rw [h]; exact fun _ _ => Weighted.diag _ _)).1

theorem mass_le_total (C : Code X v) : C.mass ≤ total X v := by
  classical
  unfold mass
  rw [← sum_weight, ← sum_image C.injective.injOn]
  exact sum_le_univ_sum_of_nonneg weight_nonneg

def join (A : Code X u) (B : Code X v) : Code X (u + v) where
  Index := A.Index × B.Index
  word r i := Fin.append (A.word r.1 i) (B.word r.2 i)
  independent r s t h := by
    have ha := A.independent r.1 s.1 t.1 fun i j => by
      simpa using h i (Fin.castAdd (v i) j)
    have hb := B.independent r.2 s.2 t.2 fun i j => by
      simpa using h i (Fin.natAdd (u i) j)
    exact ⟨Prod.ext ha.1 hb.1, Prod.ext ha.2 hb.2⟩

omit [DecidableEq ι] in
theorem mass_join (A : Code X u) (B : Code X v) : (A.join B).mass = A.mass * B.mass := by
  unfold mass
  change (∑ r : A.Index × B.Index, weight X ((A.join B).word r)) = _
  rw [Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [weight_split]
  simp [join]

omit [DecidableEq ι] in
theorem repeat_mass (A : Code X u) {m : ℕ} (hm : 0 < m) :
    ∃ B : Code X (m • u), B.mass = A.mass ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    change ∃ B : Code X (1 • u), B.mass = A.mass ^ 1
    rw [one_smul, pow_one]
    exact ⟨A, rfl⟩
  | succ m _ ih =>
    obtain ⟨B, hB⟩ := ih
    rw [succ_nsmul]
    exact ⟨B.join A, by rw [mass_join, hB, pow_succ]⟩

def suffix (C : Code X (u + v)) (r : C.Index) : Word X v :=
  fun i j => C.word r i (Fin.natAdd (u i) j)

open Classical in
noncomputable def fiber (C : Code X (u + v)) (w : Word X v) : Code X u where
  Index := {r // C.suffix r = w}
  word r i j := C.word r.val i (Fin.castAdd (v i) j)
  independent r s t h := by
    have hc := C.independent r.val s.val t.val fun i l => by
      refine Fin.addCases (m := u i) (n := v i) (h i) ?_ l
      intro j
      change (X i).H (C.suffix r.val i j) (C.suffix s.val i j) (C.suffix t.val i j)
      rw [r.property, s.property, t.property]
      exact (X i).diag _
    exact ⟨Subtype.ext hc.1, Subtype.ext hc.2⟩

theorem mass_fibers (C : Code X (u + v)) :
    C.mass = ∑ w : Word X v, (C.fiber w).mass * weight X w := by
  classical
  unfold mass
  rw [← Fintype.sum_fiberwise C.suffix]
  apply sum_congr rfl
  intro w _
  rw [sum_mul]
  apply sum_congr rfl
  intro r _
  rw [weight_split]
  change _ * weight X (C.suffix r.val) = _
  rw [r.property]
  rfl

end Code

variable (X)

/-- Natural block lengths m, with only positive code weights entering the logarithm. -/
def logRates (v : ι → ℕ) : Set ℝ :=
  {r | ∃ m : ℕ, 0 < m ∧ ∃ C : Code X (m • v), 0 < C.mass ∧ r = logb 2 C.mass / m}

noncomputable def F (v : ι → ℕ) := sSup (logRates X v)

variable {X} (hX : Positive X)

include hX

omit [DecidableEq ι] in
theorem total_pos (u : ι → ℕ) : 0 < total X u := by
  apply prod_pos
  intro i _
  apply pow_pos
  obtain ⟨a, ha⟩ := hX i
  apply lt_of_lt_of_le (show 0 < ((X i).mass a : ℝ) by exact_mod_cast ha)
  exact single_le_sum (f := fun x => ((X i).mass x : ℝ)) (fun _ _ => by positivity) (mem_univ a)

omit [DecidableEq ι] in
theorem rates_nonempty (u : ι → ℕ) : (logRates X u).Nonempty := by
  choose a ha using hX
  let C : Code X (1 • u) :=
    { Index := Unit
      word := fun _ i _ => a i
      independent := fun _ _ _ _ => ⟨rfl, rfl⟩ }
  refine ⟨_, 1, by decide, C, ?_, rfl⟩
  simp only [Code.mass, C, Fintype.sum_unique, weight]
  exact prod_pos fun i _ => prod_pos fun _ _ => by exact_mod_cast ha i

omit hX in
theorem rate_total (u : ι → ℕ) : ∀ r ∈ logRates X u, r ≤ logb 2 (total X u) := by
  rintro r ⟨m, hm, C, hC, rfl⟩
  have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hC C.mass_le_total
  rw [total_smul, logb_pow] at h
  rw [div_le_iff₀ (by positivity : 0 < (m : ℝ)), mul_comm]
  exact h

theorem F_le_total (u : ι → ℕ) : F X u ≤ logb 2 (total X u) :=
  csSup_le (rates_nonempty hX u) (rate_total (X := X) u)

omit hX in
theorem code_bound {m : ℕ} (hm : 0 < m) (C : Code X (m • u)) (hC : 0 < C.mass) :
    logb 2 C.mass ≤ (m : ℝ) * F X u := by
  rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < (m : ℝ))]
  exact le_csSup ⟨_, rate_total (X := X) u⟩ ⟨m, hm, C, hC, rfl⟩

omit hX in
theorem mass_bound {m : ℕ} (hm : 0 < m) (C : Code X (m • u)) :
    C.mass ≤ (2 : ℝ) ^ ((m : ℝ) * F X u) := by
  rcases C.mass_nonneg.eq_or_lt with h|h
  · rw [← h]
    positivity
  have ht := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (code_bound (X := X) hm C h)
  rwa [rpow_logb (by norm_num) (by norm_num) h] at ht

omit [DecidableEq ι] in
theorem F_le {a : ℝ}
    (hc : ∀ (m : ℕ), 0 < m → ∀ C : Code X (m • u), 0 < C.mass →
      logb 2 C.mass ≤ m * a) : F X u ≤ a := by
  refine csSup_le (rates_nonempty hX u) ?_
  rintro r ⟨m, hm, C, hC, rfl⟩
  rw [div_le_iff₀ (by positivity : 0 < (m : ℝ)), mul_comm]
  exact hc m hm C hC

theorem F_super (u v : ι → ℕ) : F X u + F X v ≤ F X (u + v) := by
  rw [← le_sub_iff_add_le]
  apply F_le hX
  intro m hm C hC
  rw [← div_le_iff₀' (by positivity : 0 < (m : ℝ)), le_sub_comm]
  apply F_le hX
  intro n hn D hD
  obtain ⟨A, hA⟩ := C.repeat_mass hn
  obtain ⟨B, hB⟩ := D.repeat_mass hm
  have h : ∀ R : Code X ((n • m • u) + (m • n • v)), 0 < R.mass →
      logb 2 R.mass ≤ ((n : ℝ) * m) * F X (u + v) := by
    rw [smul_smul, smul_smul, Nat.mul_comm m n, ← smul_add, ← Nat.cast_mul]
    exact fun R hR => code_bound (X := X) (Nat.mul_pos hn hm) R hR
  have hh := h (A.join B)
  rw [Code.mass_join, hA, hB, logb_mul (by positivity) (by positivity), logb_pow, logb_pow] at hh
  specialize hh (by positivity)
  field_simp
  linarith

theorem F_power (n : ℕ) (u : ι → ℕ) : F X (n • u) = n * F X u := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [zero_smul, Nat.cast_zero, zero_mul]
    refine le_antisymm ?_ ?_
    · simpa [total] using F_le_total hX 0
    · let C : Code X (1 • (0 : ι → ℕ)) :=
        { Index := Unit
          word := fun _ i j => Fin.elim0 j
          independent := fun _ _ _ _ => ⟨rfl, rfl⟩ }
      have hc : C.mass = 1 := by simp [C, Code.mass, weight]
      have h := code_bound (X := X) (by decide : 0 < 1) C (by rw [hc]; norm_num)
      simpa [hc] using h
  apply le_antisymm
  · apply F_le hX
    intro m hm
    rw [smul_smul, ← mul_assoc, ← Nat.cast_mul]
    exact fun C hC => code_bound (X := X) (Nat.mul_pos hm hn) C hC
  · rw [← le_div_iff₀' (by positivity : 0 < (n : ℝ))]
    apply F_le hX
    intro m hm C hC
    obtain ⟨R, hR⟩ := C.repeat_mass hn
    have h : ∀ D : Code X (n • m • u), 0 < D.mass →
        logb 2 D.mass ≤ m * F X (n • u) := by
      rw [smul_smul, Nat.mul_comm, ← smul_smul]
      exact fun D hD => code_bound (X := X) hm D hD
    have hh := h R (by rw [hR]; positivity)
    rw [hR, logb_pow] at hh
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (n : ℝ)), mul_comm]
    exact hh

theorem F_subadd_total (u v : ι → ℕ) :
    F X (u + v) ≤ F X u + logb 2 (total X v) := by
  apply F_le hX
  intro m hm
  rw [smul_add]
  intro C hC
  have h : C.mass ≤ (2 : ℝ) ^ (m * F X u) * (total X v) ^ m := by
    rw [C.mass_fibers, ← total_smul, ← sum_weight, mul_sum]
    exact sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_right (mass_bound (X := X) hm (C.fiber w)) (weight_nonneg _)
  have h' := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hC h
  have ht := total_pos hX v
  rwa [mul_add, ← logb_pow, ← logb_rpow (b := 2) (by norm_num) (by norm_num)
    (x := (m : ℝ) * F X u), ← logb_mul (by positivity) (by positivity)]

/-- Log weighted capacity of actual codes satisfies all the hypotheses
for the lattice slope construction. -/
noncomputable def growth (X : ι → Weighted) (h : Positive X) : Growth ι where
  F := F X
  upper i := logb 2 (total X (e i))
  power := F_power h
  super := F_super h
  bound z i := sub_le_iff_le_add'.mpr (F_subadd_total h z (e i))

theorem simultaneous (t : ι) : Nonempty ((growth X hX).Limit t) :=
  Growth.simultaneous _ _

omit hX
variable {t : ι} {m : ℕ}

omit [Fintype ι] in
/-- The multiplicities m·eₜ recover ordinary length m words. -/
theorem length_eq : (m • e t) t = m := by simp [e]

omit [Fintype ι] in
theorem active_eq {i : ι} (j : Fin ((m • e t) i)) : i = t := by
  by_contra hi
  have hj := j.isLt
  simp [e, hi] at hj

def pack (w : Fin m → (X t).Letter) : Word X (m • e t) := by
  intro i j
  have h := active_eq j
  subst i
  exact w (Fin.cast length_eq j)

def unpack (w : Word X (m • e t)) : Fin m → (X t).Letter :=
  fun j => w t (Fin.cast length_eq.symm j)

omit [Fintype ι] in
theorem unpack_pack (w : Fin m → (X t).Letter) : unpack (pack w) = w := by
  ext j
  simp [pack, unpack]

omit [Fintype ι] in
theorem unpack_isCode (C : Code X (m • e t)) :
    IsCode (X t).H (fun i => unpack (C.word i)) := by
  intro i j l h
  apply C.independent
  intro a b
  have ha := active_eq b
  subst a
  simpa [unpack] using h (Fin.cast length_eq b)

def packCode {κ : Type} [Fintype κ] {w : κ → Fin m → (X t).Letter}
    (h : IsCode (X t).H w) : Code X (m • e t) where
  Index := κ
  word i := pack (w i)
  independent i j l hw := by
    apply h
    intro c
    simpa [pack] using hw t (Fin.cast length_eq.symm c)

theorem unit_mass (hu : ∀ a, (X t).mass a = 1) (C : Code X (m • e t)) :
    C.mass = Fintype.card C.Index := by
  have he : ∀ w : Word X (m • e t), weight X w = 1 := by
    intro w
    apply prod_eq_one
    intro i _
    apply prod_eq_one
    intro j _
    have hi := active_eq j
    subst i
    simp [hu]
  simp [Code.mass, he]

include hX

/-- At a unit-weight letter of the family the two definitions agree. -/
theorem unit_capacity (hu : ∀ a, (X t).mass a = 1) :
    (2 : ℝ) ^ F X (e t) = capacity (X t).H := by
  obtain ⟨a, _⟩ := hX t
  have : Nonempty (X t).Letter := ⟨a⟩
  have hp := lt_of_lt_of_le zero_lt_one (one_le_capacity (X t).diag)
  apply le_antisymm
  · have hF : F X (e t) ≤ logb 2 (capacity (X t).H) := by
      apply F_le hX
      intro n hn C hC
      rw [← logb_pow]
      apply logb_le_logb_of_le (by norm_num) hC
      rw [unit_mass hu]
      exact (unpack_isCode C).card_le_capacity_pow (X t).diag hn
    have h := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hF
    rwa [rpow_logb (by norm_num) (by norm_num) hp] at h
  · apply capacity_le (by positivity)
    intro n hn κ f w hw
    have h := mass_bound hn (packCode (X := X) (t := t) hw)
    rw [unit_mass hu, mul_comm, rpow_mul_natCast (by norm_num)] at h
    exact h

theorem exact_target (hu : ∀ a, (X t).mass a = 1) (A : (growth X hX).Limit t) :
    A.value t = capacity (X t).H := by
  rw [Growth.Limit.value, A.target]
  exact unit_capacity hX hu

omit hX

def weak (x y z : Word X v) : Prop :=
  ∀ i c, (X i).H (x i c) (y i c) (z i c)

def left (x : Word X (u + v)) : Word X u :=
  fun i c => x i (Fin.castAdd (v i) c)

def right (x : Word X (u + v)) : Word X v :=
  fun i c => x i (Fin.natAdd (u i) c)

def append (x : Word X u) (y : Word X v) : Word X (u + v) :=
  fun i => Fin.append (x i) (y i)

omit [DecidableEq ι] [Fintype ι] in
theorem weak_iff (x y z : Word X (u + v)) :
    weak x y z ↔ weak (left x) (left y) (left z) ∧ weak (right x) (right y) (right z) := by
  refine ⟨fun h => ⟨fun i c => h i _, fun i c => h i _⟩, ?_⟩
  rintro ⟨hl, hr⟩ i c
  exact Fin.addCases (m := u i) (n := v i) (hl i) (hr i) c

omit [DecidableEq ι] [Fintype ι] in
theorem left_append (x : Word X u) (y : Word X v) : left (append x y) = x := by
  funext i c
  simp [left, append]

omit [DecidableEq ι] [Fintype ι] in
theorem right_append (x : Word X u) (y : Word X v) : right (append x y) = y := by
  funext i c
  simp [right, append]

omit [DecidableEq ι] in
theorem weight_append (x : Word X u) (y : Word X v) :
    weight X (append x y) = weight X x * weight X y := by
  rw [weight_split]
  simp [append]

omit [Fintype ι] in
theorem weak_unpack (x y z : Word X (m • e t)) :
    weak x y z ↔ ∀ c, (X t).H (unpack x c) (unpack y c) (unpack z c) := by
  refine ⟨fun h c => h t _, ?_⟩
  intro h i c
  have hi := active_eq c
  subst i
  simpa [unpack] using h (Fin.cast length_eq c)

theorem weight_unpack (x : Word X (m • e t)) :
    weight X x = ∏ c, ((X t).mass (unpack x c) : ℝ) := by
  unfold weight
  rw [Fintype.prod_eq_single t]
  · exact ((finCongr length_eq.symm).prod_comp (fun c => ((X t).mass (x t c) : ℝ))).symm
  · intro i hi
    exact prod_eq_one fun j _ => (hi (active_eq j)).elim

/-- Reading of one tensor power into a second, preserving weak triples
in the inverse direction and weights in the forward direction. -/
structure Emb (X : ι → Weighted) (u v : ι → ℕ) where
  map : Word X u → Word X v
  projects : ∀ x y z, weak (map x) (map y) (map z) → weak x y z
  weights : ∀ x, weight X (map x) = weight X x

namespace Emb

def context (E : Emb X u v) (z : ι → ℕ) : Emb X (z + u) (z + v) where
  map x := append (left x) (E.map (right x))
  projects x y t h := by
    rw [weak_iff] at h ⊢
    simp only [left_append, right_append] at h
    exact ⟨h.1, E.projects _ _ _ h.2⟩
  weights x := by
    rw [weight_append, E.weights]
    exact (weight_split x).symm

def code (E : Emb X u v) (C : Code X u) : Code X v where
  Index := C.Index
  word r := E.map (C.word r)
  independent r s t h := C.independent r s t (E.projects _ _ _ h)

omit [DecidableEq ι] in
theorem code_mass (E : Emb X u v) (C : Code X u) : (E.code C).mass = C.mass := by
  unfold Code.mass
  exact sum_congr rfl fun r _ => E.weights (C.word r)

end Emb

/-- The same argument handles comparison with a product of two graphs. -/
structure Chart (X : ι → Weighted) (v : ι → ℕ) (Y : Weighted) (m : ℕ) where
  read : Word X v → Fin m → Y.Letter
  write : (Fin m → Y.Letter) → Word X v
  inverse : ∀ w, read (write w) = w
  iff_weak : ∀ x y z, weak x y z ↔ ∀ c, Y.H (read x c) (read y c) (read z c)
  weight_eq : ∀ x, weight X x = ∏ c, (Y.mass (read x c) : ℝ)

namespace Chart
variable {Y Z : Weighted}

noncomputable def single (X : ι → Weighted) (i : ι) (m : ℕ) :
    Chart X (m • e i) (X i) m where
  read := unpack
  write := pack
  inverse := unpack_pack
  iff_weak := weak_unpack
  weight_eq := weight_unpack

def product (A : Chart X u Y m) (B : Chart X v Z m) :
    Chart X (u + v) (Y.prod Z) m where
  read x c := (A.read (left x) c, B.read (right x) c)
  write w := append (A.write fun c => (w c).1) (B.write fun c => (w c).2)
  inverse w := by
    simp [left_append, right_append, A.inverse, B.inverse]
    rfl
  iff_weak x y z := by
    rw [weak_iff, A.iff_weak, B.iff_weak]
    exact forall_and.symm
  weight_eq x := by
    change weight X x = ∏ c, ((Y.mass _ * Z.mass _ : NNReal) : ℝ)
    rw [weight_split]
    change weight X (left x) * weight X (right x) = _
    rw [A.weight_eq, B.weight_eq]
    simp [prod_mul_distrib]

def embed (A : Chart X u Y m) (B : Chart X v Z m) (r : Weighted.Reading Y Z) :
    Emb X u v where
  map x := B.write (fun c => r.word (A.read x c))
  projects x y z h := by
    rw [B.iff_weak, B.inverse, B.inverse, B.inverse] at h
    exact (A.iff_weak _ _ _).mpr fun c => r.projects _ _ _ (h c)
  weights x := by
    rw [B.weight_eq, B.inverse, A.weight_eq]
    simp [r.weights]

end Chart

include hX

theorem F_compare (E : ∀ m : ℕ, Emb X (m • u) (m • v)) (z : ι → ℕ) :
    F X (z + u) ≤ F X (z + v) := by
  apply F_le hX
  intro m hm
  rw [smul_add]
  intro C hC
  have h : ∀ D : Code X (m • z + m • v), 0 < D.mass →
      logb 2 D.mass ≤ (m : ℝ) * F X (z + v) := by
    rw [← smul_add]
    exact fun D hD => code_bound hm D hD
  have h' := h (((E m).context (m • z)).code C)
  rw [Emb.code_mass] at h'
  exact h' hC

theorem reading (A : (growth X hX).Limit t) (i j : ι)
    (r : Weighted.Reading (X i) (X j)) : A.value i ≤ A.value j := by
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  have h := A.compare i j 0 fun z => by
    rw [add_zero]
    exact F_compare hX (u := e i) (v := e j)
      (fun m => (Chart.single X i m).embed (Chart.single X j m) r) z
  simpa using h

theorem product (A : (growth X hX).Limit t) (i j k : ι)
    (h : X k = (X i).prod (X j)) : A.value k = A.value i * A.value j := by
  have c (m : ℕ) : Nonempty (Chart X (m • (e i + e j)) (X k) m) := by
    rw [h, smul_add]
    exact ⟨(Chart.single X i m).product (Chart.single X j m)⟩
  let r : Weighted.Reading (X k) (X k) :=
    ⟨id, fun _ _ _ => id, fun _ => rfl⟩
  let B := fun m => Classical.choice (c m)
  apply A.value_product i j k
  intro z
  apply le_antisymm
  · exact F_compare hX (u := e k) (v := e i + e j)
      (fun m => (Chart.single X k m).embed (B m) r) z
  · exact F_compare hX (u := e i + e j) (v := e k)
      (fun m => (B m).embed (Chart.single X k m) r) z

end Shannon.Tensor
