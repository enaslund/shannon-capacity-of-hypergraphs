module

public import Shannon.ChainWords

@[expose] public section

/-!
# Outside coordinates and their distribution

An upper contains the ones, the exceptional coordinate, and all the
padding. Adjacent uppers share a lower and differ by at most one axis.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain
open Tensor Target Flags Axial
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : Word ι} {j r : ℕ} {a : Fin 3}

omit [Fintype ι] in
private lemma mem_axis {T : Finset ι} {b : ι} : axis b ∈ coordinate T ↔ b ∈ T := by
  constructor
  · intro h
    by_contra p
    have t := h b p
    simp [axis] at t
  · intro h c hc
    simp [axis, show c ≠ b from fun e => hc (e ▸ h)]

def basis (ι : Type) [Fintype ι] [DecidableEq ι] (j : ℕ) :
    Chart (Ambient ι j) (Word ι) where
  I := Axes ι j
  axes := Finset.univ
  e := axis
  p := LinearMap.proj
  U x := (chart j x).2
  tip x := if h : single (pad j x) then h.choose else Sum.inr 0
  dual i _ k _ := by
    change axis k i = _
    by_cases e : i = k <;> simp [axis, e]
  zero x b _ hb v hv := by
    change axis b ∉ coordinate _ at hb
    exact hv b (mt mem_axis.mpr hb)

private lemma count (hx : x ∈ flags a r) :
    ((basis ι j).axes.filter fun b => (basis ι j).e b ∈ (basis ι j).U x).card =
      j + 2 + r + 1 + 1 := by
  let U := Finset.univ.filter fun b => pad j x b ≠ 0
  have eq : ((basis ι j).axes.filter fun b => (basis ι j).e b ∈ (basis ι j).U x) = U := by
    change Finset.univ.filter (fun b => axis b ∈ coordinate U) = U
    ext b; simp [mem_axis]
  erw [eq, ← coordinate_rank (ι := Axes ι j)]
  exact ((system ι j r a).dims hx).2.2

def outsideSize (ι : Type) [Fintype ι] (r : ℕ) := Fintype.card ι - (r + 1)

private lemma apart (ι : Type) [Fintype ι] [DecidableEq ι] (j r : ℕ) (a : Fin 3) :
    Chart.Distinct (words ι) (chart j) (flags a r) := by
  intro x y z hx hy hz e ne le
  let S (x : Word ι) := Finset.univ.filter fun t => pad j x t ≠ 0
  have size {w} (h : w ∈ flags a r) : (S w).card = j + 2 + r + 1 + 1 := by
    rw [← coordinate_rank (ι := Axes ι j)]
    exact ((system ι j r a).dims h).2.2
  have sub : S y ⊆ S x := by
    intro t ht
    exact mem_axis.mp (le (mem_axis.mpr ht))
  have yx : S y = S x := Finset.eq_of_subset_of_card_le sub (by rw [size hx, size hy])
  have zx : S z = S x := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [size hx, size hz])
    intro t ht
    by_contra h
    have zero {w : Word ι} (v : t ∉ S w) : pad j w t = 0 := by simpa [S] using v
    have ex := zero h
    have ey := zero (fun p => h (sub p))
    have eq := pad_line j e t
    rw [ex, ey] at eq
    exact (Finset.mem_filter.mp ht).2 (by simpa [C3] using eq)
  apply ne
  funext t
  have mem (v : Word ι) : Sum.inl t ∈ S v ↔ v t ≠ 0 := by erw [Finset.mem_filter]; simp [pad]
  have b : y t ≠ 0 ↔ x t ≠ 0 := by rw [← mem, ← mem, yx]
  have c : z t ≠ 0 ↔ x t ≠ 0 := by rw [← mem, ← mem, zx]
  exact (show ∀ i j k : Fin 3, C3 i j k → (j ≠ 0 ↔ i ≠ 0) → (k ≠ 0 ↔ i ≠ 0) → i = j by
    unfold C3; decide) _ _ _ (e t) b c

private lemma tip (j : ℕ) (hx : x ∈ flags a r) :
    ∀ t, pad j x t = 2 ↔ t = (basis ι j).tip x := by
  have h := pad_single j (in_flags.mp hx).1
  simpa only [basis, dite_eq_left h] using h.choose_spec

private lemma leg (j : ℕ) (hx : x ∈ flags a r) :
    (chart j x).2 ⊓ ((basis ι j).p ((basis ι j).tip x)).ker ≤ (chart j x).1 := by
  intro v hv b hb
  have g : pad j x b ≠ 1 := by simpa [ones] using hb
  by_cases h : pad j x b = 2
  · rw [(tip j hx b).mp h]
    exact hv.2
  exact hv.1 b (by simp [(show ∀ i : Fin 3, i ≠ 1 → i ≠ 2 → i = 0 by decide) _ g h])

private lemma directed (j : ℕ) {x y z : Word ι} (hx : x ∈ flags a r)
    (hy : y ∈ flags a r) (hz : z ∈ flags a r) (e : (words ι).H x y z) (ne : x ≠ y)
    (p : Edge (chart j x) (chart j y) (chart j z)) : (basis ι j).Cycle x y z := by
  have step {x y z : Word ι} (hx : x ∈ flags a r) (hy : y ∈ flags a r)
      (hz : z ∈ flags a r) (e : (words ι).H x y z) (ne : x ≠ y)
      (p : Edge (chart j x) (chart j y) (chart j z)) : (basis ι j).Step x y z := by
    let b := (basis ι j).tip y
    have u : (chart j y).2 ≤ adjoin (chart j x).2 (axis b) := by
      have t := p.next
      rw [chart, flag_eq (tip j hy)] at t ⊢
      exact sup_le (t.trans le_sup_left) le_sup_right
    refine ⟨u, mem_axis.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)⟩
    have zero : pad j x b = 0 := by
      by_contra h
      exact apart ι j r a hx hy hz e ne (u.trans (adjoin_le le_rfl
        (mem_axis.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))
    have v := pad_line j e b
    rw [zero, (tip j hy b).mpr rfl] at v
    exact (show ∀ t : Fin 3, C3 0 2 t → t ≠ 0 by unfold C3; decide) _ v
  have ny : y ≠ z := by rintro rfl; exact ne (diagonal e)
  have nz : z ≠ x := by rintro rfl; exact ne (diagonal (rot e)).symm
  exact ⟨step hx hy hz e ne p, step hy hz hx (rot e) ny p.rotate,
    step hz hx hy (rot (rot e)) nz p.rotate.rotate⟩

theorem scope (ι : Type) [Fintype ι] [DecidableEq ι] (j r : ℕ) (a : Fin 3) :
    Scope (some (outsideSize ι r)) (words ι) (chart j) (flags a r) := by
  intro n e
  cases e
  let C := basis ι j
  refine ⟨⟨fun e => rot e, fun e => swap e⟩, C, ⊤, ⟨fun _ _ => (top_inf_eq _).symm,
    fun _ _ hi hk => (count hi).trans (count hk).symm, ?_, ?_⟩, ?_, apart ι j r a⟩
  · intro x hx
    refine ⟨Finset.mem_univ (α := Axes ι j) _,
      mem_axis.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ (α := Axes ι j) _, ?_⟩),
      leg j hx⟩
    rw [(tip j hx _).mpr rfl]
    decide
  · intro x y z hx hy hz e ne
    rcases (system ι j r a).edges hx hy hz e with ⟨rfl, _⟩ | p | p
    · contradiction
    · exact .inl (directed j hx hy hz e ne p)
    · have nx : x ≠ z := by rintro rfl; exact ne (diagonal (rot e)).symm
      exact .inr (directed j hx hz hy (swap (rot (rot e))) nx p)
  · intro x hx
    have a := Finset.card_filter_add_card_filter_not (s := C.axes) (fun b => C.e b ∈ C.U x)
    rw [show (C.axes.filter fun b => C.e b ∈ C.U x).card = j + 2 + r + 1 + 1 from count hx] at a
    have e : C.axes.card = Fintype.card ι + (j + 3) := by
      change (Finset.univ : Finset (Axes ι j)).card = _
      simp [Axes]
    have u : C.outside ⊤ x = C.axes.filter fun b => C.e b ∉ C.U x := by
      simp [Chart.outside]
    rw [u, outsideSize]
    omega

/-! ## Summing over adjacent ranks

Group words with one exceptional letter by their number of ones.
Place binary words one rank higher. The extra slot accommodates the
all-ones word. Within a fixed residue both partitions preserve mass.
-/

attribute [local instance high] choiceEq

abbrev Slot (ι : Type) [Fintype ι] := Fin (Fintype.card ι + 2)

def up (x : Word ι) : Slot ι := ⟨(ones x).card, by
  have := Finset.card_le_univ (ones x); omega⟩

def down (x : Word ι) : Slot ι := ⟨(ones x).card + 1, by
  have := Finset.card_le_univ (ones x); omega⟩

lemma flags_mass (w : Word ι → ℝ) (a : Fin 3) :
    ∑ l : Slot ι, ∑ i ∈ flags a l.val, w i = ∑ i ∈ byRes single a, w i := by
  have e (l : Slot ι) : flags a l.val = (byRes single a).filter (fun x => up x = l) := by
    ext x
    simp [flags, up, Fin.ext_iff]
  simp_rw [e]
  exact Finset.sum_fiberwise _ _ _

lemma marks_mass (w : Word ι → ℝ) (a : Fin 3) :
    ∑ l : Slot ι, ∑ i ∈ marks a l.val, w i = ∑ i ∈ byRes binary a, w i := by
  have e (l : Slot ι) : marks a l.val = (byRes binary a).filter (fun x => down x = l) := by
    ext x
    simp [marks, down, Fin.ext_iff]
  simp_rw [e]
  exact Finset.sum_fiberwise _ _ _

/-! ## The binomial law of the outside size

In a one-exception word the outside axes are exactly its zeros.
The other letters are equiprobable, so averaging a rank-dependent
credit requires one more application of the binomial averaging operator.
-/

variable {n : ℕ}

def zeros (x : Word (Fin n)) := (Finset.univ.filter (x · = 0)).card

lemma size_eq {x : Word (Fin n)} (h : single x) :
    outsideSize (Fin n) (ones x).card = zeros x := by
  obtain ⟨i, hi⟩ := h
  have e : (ones x).card + zeros x + 1 = n := by
    have one : 1 = ∑ j : Fin n, if x j = 2 then 1 else (0 : ℕ) := by simp [hi]
    unfold zeros ones
    conv_lhs => rhs; rw [one]
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    have e : ∀ b : Fin 3, (if b = 1 then 1 else 0) + (if b = 0 then 1 else 0) +
        (if b = 2 then 1 else 0) = (1 : ℕ) := by decide
    refine Eq.trans (b := ∑ _ : Fin n, (1 : ℕ)) ?_ (by simp)
    exact Finset.sum_congr rfl fun j _ => e (x j)
  rw [outsideSize, Fintype.card_fin]
  omega

def piece (ρ : Fin n → ℝ) (P : Word (Fin n) → Prop) (z : ℕ → ℝ) :=
  ∑ i ∈ Finset.univ.filter P, z (zeros i) * mass ρ i

lemma cons_sum (ρ : Fin (n + 1) → ℝ) (P : Word (Fin (n + 1)) → Prop)
    (z : ℕ → ℝ) :
    piece ρ P z = ∑ i : Fin 3, digit (ρ 0) i *
      piece (fun j => ρ j.succ) (fun x => P (Fin.cons i x))
        (fun t => z ((if i = 0 then 1 else 0) + t)) := by
  let e := Fin.consEquiv (n := n) fun _ => Fin 3
  rw [piece, Finset.sum_filter, ← Fintype.sum_equiv e (fun a => if P (e a) then
    z (zeros (e a)) * mass ρ (e a) else 0) _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [piece, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have r : zeros (e (i, x)) = (if i = 0 then 1 else 0) + zeros x := by
    unfold zeros; rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    simp [e]
  have m : mass ρ (e (i, x)) = digit (ρ 0) i * mass (fun j => ρ j.succ) x := by
    simp [mass, e, Fin.prod_univ_succ]
  rw [r, m, mul_ite, mul_zero, mul_left_comm]
  rfl

private lemma pair_mass (ρ : Fin n → ℝ) (z : ℕ → ℝ) : piece ρ binary z = bin n z := by
  induction n generalizing z with
  | zero =>
    have h : (fun x : Word (Fin 0) => z (zeros x) * mass ρ x) = fun _ => z 0 := by
      funext x; simp [zeros, mass]
    unfold piece
    rw [h]
    have hb : ∀ x : Word (Fin 0), binary x := by simp [binary]
    simp [hb, bin, Word]
  | succ n ih =>
    rw [cons_sum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one, bin]
    have e (i : Fin 3) : (fun x : Word (Fin n) => binary (Fin.cons i x)) = fun x =>
        i ≠ 2 ∧ binary x := by
      funext x; simp [binary, Fin.forall_fin_succ]
    have empty (ρ : Fin n → ℝ) (z : ℕ → ℝ) : piece ρ (fun _ => False) z = 0 := by simp [piece]
    norm_num [e, digit, empty, add_comm 1, ih]
    ring

lemma tip_mass (ρ : Fin (n + 1) → ℝ) (z : ℕ → ℝ) :
    piece ρ single z = bin n z * ∑ i, ρ i := by
  have step (m : ℕ) (ρ : Fin (m + 1) → ℝ) (z : ℕ → ℝ) :
      let r (j : Fin m) := ρ j.succ
      piece ρ single z = 1 / 2 * piece r single (fun i => z (i + 1)) +
        1 / 2 * piece r single z + ρ 0 * bin m z := by
    have e (i : Fin 3) : (fun x : Word (Fin m) => single (Fin.cons i x)) = fun x =>
        (i = 2 ∧ binary x) ∨ (i ≠ 2 ∧ single x) := by
      funext x
      simp only [single, binary, Fin.exists_fin_succ, Fin.forall_fin_succ,
        Fin.cons_zero, Fin.cons_succ,
        Fin.succ_ne_zero, Fin.succ_inj, (fun k : Fin m => Ne.symm (Fin.succ_ne_zero k)),
          exists_and_left, iff_false, iff_true, ne_eq, eq_self]
    rw [cons_sum, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    norm_num [e, digit, add_comm 1, pair_mass]
    ring
  induction n generalizing z with
  | zero =>
    have p (r : Fin 0 → ℝ) (z : ℕ → ℝ) : piece r single z = 0 := by
      have hs : ∀ x : Word (Fin 0), ¬single x := by simp [single]
      simp [piece, hs]
    rw [step, Fin.sum_univ_one]
    simp [p, mul_comm]
  | succ n ih =>
    rw [step, Fin.sum_univ_succ]
    rw [ih, ih, bin]
    ring

end Shannon.Layer.Active.Chain
