module

public import Z4ThreeTerm.Auxiliary

/-!
# An ordered quotient inequality

Fix class counts within each batch. Shift the rank of a class by the
batch index so that different classes can share one auxiliary code.
A change at a maximal rank would force a change at a higher rank.
The main result `paySum` turns this construction into a sum of rates.
-/

@[expose] public section

namespace Z4ThreeTerm.Rec
open Finset

/-! ## A type with both sufficient mass and enough four-bit slots -/

section
open Filter

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

abbrev Hist (I : Type) (m : ℕ) := I → Fin (m + 1)
abbrev Occ (a : Fin m → I) (i : I) := {j // a j = i}

def counts (a : Fin m → I) : Hist I m := fun i =>
  ⟨Fintype.card (Occ a i), Nat.lt_succ_of_le (by
    simpa using Fintype.card_le_of_injective (fun j : Occ a i => j.val) Subtype.val_injective)⟩

abbrev Batch (n : Hist I m) := {a : Fin m → I // counts a = n}
abbrev Slot (n : Hist I m) := (i : I) × Fin (n i).val

noncomputable def link (n : Hist I m) (a : Batch n) (i : I) :=
  Fintype.equivFinOfCardEq
    (show Fintype.card (Occ a.val i) = (n i).val from
      congrArg (fun x : Hist I m => (x i).val) a.property)

noncomputable def seats (n : Hist I m) (a : Batch n) : Fin m ≃ Slot n :=
  (Equiv.sigmaFiberEquiv a.val).symm.trans (Equiv.sigmaCongrRight (link n a))

noncomputable def wt (n : Hist I m) (v : I → ℝ) : ℝ := ∏ i, v i ^ (n i).val

omit [DecidableEq I] in
theorem wt_pos (n : Hist I m) {v : I → ℝ} (hv : ∀ i, 0 < v i) : 0 < wt n v :=
  prod_pos fun i _ => pow_pos (hv i) _

omit [DecidableEq I] in
theorem wt_mul (n : Hist I m) (v w : I → ℝ) :
    wt n (fun i => v i * w i) = wt n v * wt n w := by simp only [wt, mul_pow, prod_mul_distrib]

omit [DecidableEq I] in
theorem wt_slots (n : Hist I m) (v : I → ℝ) :
    ∏ j : Slot n, v j.1 = wt n v := by
  rw [Fintype.prod_sigma]
  simp [wt]

theorem wt_batch {n : Hist I m} (v : I → ℝ) (a : Batch n) :
    ∏ j, v (a.val j) = wt n v := by
  rw [← wt_slots]
  exact (seats n a).prod_comp (fun j => v j.1)

theorem sum_types (m : ℕ) (v : I → ℝ) :
    (∑ i, v i) ^ m = ∑ n : Hist I m, (Fintype.card (Batch n) : ℝ) * wt n v := by
  classical
  calc
    _ = ∏ _ : Fin m, ∑ i, v i := by simp
    _ = ∑ a : Fin m → I, ∏ j, v (a j) := Fintype.prod_sum (fun (_ : Fin m) i => v i)
    _ = _ := by
      rw [← Fintype.sum_fiberwise counts]
      apply Fintype.sum_congr
      intro n
      have h (a : Batch n) : (∏ j, v (a.val j)) = wt n v := wt_batch v a
      simp only [h, sum_const, card_univ, nsmul_eq_mul]

/-- Compare with a second weight vector which charges extra for scarce slots.
A large positive difference certifies a single type with enough partners. -/
theorem type_exists {v w : I → ℝ} {u C : ℝ} (hu : 0 < u) (hC : 0 < C)
    (hw : ∀ i, 0 ≤ w i) (h : u < ∑ i, v i) (hlt : ∑ i, w i < ∑ i, v i) :
    ∃ (m : ℕ) (n : Hist I m), 0 < m ∧ wt n w < wt n v ∧
      C * u ^ m < (Fintype.card (Batch n) : ℝ) * wt n v := by
  let z := max u (∑ i, w i)
  have hz := hu.trans_le (le_max_left u (∑ i, w i))
  have hv : z < ∑ i, v i := max_lt h hlt
  let k := Fintype.card I
  obtain ⟨m, hm, hm'⟩ := ((eventually_gt_atTop 0).and
    (absorb hz hv (show 0 < C + 1 by positivity) k)).exists
  have strict :
      ((m : ℝ) + 1) ^ k * (C * u ^ m) < (∑ i, v i) ^ m - (∑ i, w i) ^ m := by
    rw [lt_sub_iff_add_lt]
    have p : (∑ i, w i) ^ m ≤ ((m : ℝ) + 1) ^ k * z ^ m := by
      have h1 : 1 ≤ ((m : ℝ) + 1) ^ k := one_le_pow₀ (by simp)
      exact (pow_le_pow_left₀ (sum_nonneg fun i _ => hw i) (le_max_right u _) _).trans
        (le_mul_of_one_le_left (pow_nonneg hz.le _) h1)
    calc
      _ ≤ ((m : ℝ) + 1) ^ k * (C * z ^ m) + ((m : ℝ) + 1) ^ k * z ^ m := by
        gcongr
        exact le_max_left _ _
      _ = (C + 1) * ((m : ℝ) + 1) ^ k * z ^ m := by ring
      _ < _ := hm'
  rw [sum_types, sum_types, ← sum_sub_distrib] at strict
  have key : ∃ n : Hist I m,
      C * u ^ m < (Fintype.card (Batch n) : ℝ) * wt n v - Fintype.card (Batch n) * wt n w := by
    by_contra! bad
    apply strict.not_ge
    refine (sum_le_card_nsmul _ _ (C * u ^ m) (fun i _ => bad i)).trans_eq ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    simp only [k, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  obtain ⟨n, hn⟩ := key
  have hw' : 0 ≤ wt n w := prod_nonneg fun i _ => pow_nonneg (hw i) _
  refine ⟨m, n, hm, ?_, hn.trans_le (sub_le_self _ (by positivity))⟩
  have hh := (sub_pos.mp ((show 0 < C * u ^ m by positivity).trans hn))
  exact lt_of_mul_lt_mul_left hh (by positivity)

end

/-! ## Ordered classes with ranks shifted across batches -/

section

/-- Local instructions for the occurrences of one class. Arbitrary high masks
in the middle word are allowed. A good digit difference forces a forward move.
Equal digits permit only forward moves or the same class. -/
structure Tile (A : Board) (tag : ℕ → ℕ) (k : Kind) (i n : ℕ) where
  Key : Type
  [fin : Fintype Key]
  sym : Key → Fin n → ℕ → Letter
  inside : ∀ x j a, a < k.count → A.valid (sym x j a) ∧ tag (sym x j a).1 = i
  move : ∀ x z j a b y, a < k.count → b < k.count →
    A.valid y → Hits (sym x j a) y (sym z j b) →
    (a = b → i ≤ tag y.1) ∧ (good k a b → i < tag y.1)
  free : ∀ x y z (d e : Fin n → ℕ), (∀ j, d j < k.count) → (∀ j, e j < k.count) →
    (∀ j, Hits (sym x j (d j)) (sym y j (e j)) (sym z j (d j))) → x = z

attribute [instance] Tile.fin

variable {A : Board} {tag : ℕ → ℕ} {r m J L : ℕ} {k : Fin r → Kind}
  {P : Prices} {n : Hist (Fin r) m}

/-- Within one batch, a gain in class i must displace a previous
occurrence of i, since the class counts are fixed. -/
theorem next_change (a b : Batch n) (p : Fin m) (h : a.val p < b.val p) :
    ∃ q, a.val p < a.val q ∧ a.val q ≠ b.val q := by
  classical
  by_contra! no
  let i := b.val p
  have ha : Fintype.card (Occ a.val i) = (n i).val :=
    congrArg (fun v : Hist _ m => (v i).val) a.property
  have hb : Fintype.card (Occ b.val i) = (n i).val :=
    congrArg (fun v : Hist _ m => (v i).val) b.property
  have bad : (univ.filter fun q => a.val q = i) ⊂ (univ.filter fun q => b.val q = i) := by
    refine ⟨?_, fun h' => h.ne (mem_filter.mp (h' (show p ∈ _ from mem_filter.mpr
      ⟨mem_univ p, rfl⟩))).2⟩
    intro q hq
    have e := (mem_filter.mp hq).2
    have hh : a.val p < a.val q := h.trans_eq e.symm
    exact mem_filter.mpr ⟨mem_univ _, (no q hh).symm.trans e⟩
  have e := ha.trans hb.symm
  rw [Fintype.card_subtype, Fintype.card_subtype] at e
  exact (card_lt_card bad).ne e

namespace Shift

abbrev Coords (L m r J : ℕ) := Fin (J + r) × Fin L × Fin m
abbrev Pattern (L : ℕ) (n : Hist (Fin r) m) (J : ℕ) := Fin (J + r) → Fin L → Batch n
abbrev Parts (A : Board) (tag : ℕ → ℕ) (k : Fin r → Kind) (n : Hist (Fin r) m) :=
  ∀ i, Tile A tag (k i) i.val (n i).val
abbrev Book (L : ℕ) (P : Prices) (k : Fin r → Kind) (n : Hist (Fin r) m) :=
  Bundle L P (fun p : Slot n => k p.1) univ

variable (T : Parts A tag k n) (D : Book L P k n)

abbrev Filling := ∀ i, (T i).Key
abbrev Payload (J : ℕ) := (Fin J → D.Key) × (Fin (J + r) → Fin L → Filling T)
abbrev Input (J : ℕ) := Pattern L n J × Payload T D J

def offset (j : Fin (J + r)) (p : Slot n) := j.val + p.1.val

def readDigit (X : Payload T D J) (j : Fin (J + r)) (b : Fin L) (p : Slot n) : ℕ :=
  if h : r ≤ offset j p ∧ offset j p < r + J then
    D.letter (X.1 ⟨offset j p - r, by omega⟩) p b
  else 0

theorem read_ok (X : Payload T D J) (j : Fin (J + r)) (b : Fin L) (p : Slot n) :
    readDigit T D X j b p < (k p.1).count := by
  unfold readDigit
  split
  · exact D.ok _ _ _
  · exact Kind.pos _

noncomputable def atSlot (X : Payload T D J) (j : Fin (J + r)) (b : Fin L) (p : Slot n) :=
  (T p.1).sym (X.2 j b p.1) p.2 (readDigit T D X j b p)

theorem in_slot (X : Payload T D J) (j : Fin (J + r)) (b : Fin L) (p : Slot n) :
    A.valid (atSlot T D X j b p) ∧ tag (atSlot T D X j b p).1 = p.1.val :=
  (T p.1).inside _ _ _ (read_ok T D X j b p)

noncomputable def encode (u : Pattern L n J) (X : Payload T D J) (q : Coords L m r J) :=
  atSlot T D X q.1 q.2.1 (seats n (u q.1 q.2.1) q.2.2)

theorem tag_enc (u : Pattern L n J) (X : Payload T D J) (q : Coords L m r J) :
    tag (encode T D u X q).1 = ((u q.1 q.2.1).val q.2.2).val :=
  (in_slot T D X _ _ _).2

def row (u : Pattern L n J) (q : Coords L m r J) := (u q.1 q.2.1).val q.2.2
def rank (u : Pattern L n J) (q : Coords L m r J) := q.1.val + (row u q).val

variable {u v : Pattern L n J} {X Y Z : Payload T D J}

theorem step (h : ∀ q, Hits (encode T D u X q) (encode T D v Y q) (encode T D u Z q))
    (q : Coords L m r J) :
    let s := seats n (u q.1 q.2.1) q.2.2
    let a := readDigit T D X q.1 q.2.1 s
    let b := readDigit T D Z q.1 q.2.1 s
    (a = b → row u q ≤ row v q) ∧ (good (k s.1) a b → row u q < row v q) := by
  let p := seats n (u q.1 q.2.1) q.2.2
  have t := (T p.1).move (X.2 q.1 q.2.1 p.1) (Z.2 q.1 q.2.1 p.1) p.2 _ _
    (encode T D v Y q) (read_ok T D X q.1 q.2.1 p) (read_ok T D Z q.1 q.2.1 p)
    (in_slot T D Y _ _ _).1 (h q)
  rw [tag_enc T D v Y q] at t
  exact t

theorem force (h : ∀ q, Hits (encode T D u X q) (encode T D v Y q) (encode T D u Z q))
    (l : Fin J) (ne : X.1 l ≠ Z.1 l) :
    ∃ q, rank u q = r + l.val ∧ row u q < row v q := by
  obtain ⟨p, _, b, hb⟩ := D.sep _ _ ne
  let j : Fin (J + r) := ⟨r + l.val - p.1.val, by omega⟩
  let a := seats n (u j b)
  let q : Coords L m r J := (j, b, a.symm p)
  have eq : seats n (u j b) (a.symm p) = p := a.apply_symm_apply _
  have hr : offset j p = r + l.val := by unfold offset j; simp; omega
  refine ⟨q, ?_, ?_⟩
  · change offset j (seats n (u j b) (a.symm p)) = _
    rw [eq, hr]
  apply (step T D h q).2
  have read (W : Payload T D J) :
      readDigit T D W j b p = D.letter (W.1 l) p b := by
    rw [readDigit, dite_eq_left (by omega)]
    have e : (⟨offset j p - r, by omega⟩ : Fin J) = l := Fin.ext (by dsimp only; omega)
    rw [e]
  dsimp only [q]
  rw [eq, read, read]
  exact hb

/-- Choose the largest rank at which the midpoint changes class.
A separating digit would force a forward move at this rank. Equal
digits also force a forward move at the changed position. Either
case contradicts maximality by `next_change`. -/
theorem constant (h : ∀ q, Hits (encode T D u X q) (encode T D v Y q) (encode T D u Z q)) :
    ∀ q, row u q = row v q := by
  classical
  let changed := univ.filter fun q => row u q ≠ row v q
  intro q
  by_contra hn
  obtain ⟨p, hp, top⟩ := exists_max_image changed (rank u)
    ⟨q, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
  have contradiction (w : Coords L m r J) (he : rank u w = rank u p)
      (hlt : row u w < row v w) : False := by
    obtain ⟨j, hj, ne⟩ := next_change (u w.1 w.2.1) (v w.1 w.2.1) w.2.2 hlt
    let z : Coords L m r J := (w.1, w.2.1, j)
    have h1 : rank u z ≤ rank u p := top z (mem_filter.mpr ⟨mem_univ _, ne⟩)
    rw [← he] at h1
    exact (Nat.not_le_of_lt (Nat.add_lt_add_left hj w.1.val)) h1
  apply contradiction p rfl
  refine lt_of_le_of_ne ((step T D h p).1 ?_) (mem_filter.mp hp).2
  let s := seats n (u p.1 p.2.1) p.2.2
  unfold readDigit
  split
  · rename_i b
    let l : Fin J := ⟨rank u p - r, by change r ≤ rank u p ∧ rank u p < r + J at b; omega⟩
    have e : X.1 l = Z.1 l := by
      by_contra ne
      obtain ⟨w, hw, t⟩ := force T D h l ne
      apply contradiction w _ t
      change r ≤ rank u p ∧ rank u p < r + J at b
      dsimp only [l] at hw
      omega
    exact congrArg (fun t => D.letter t s p.2.1) e
  · rfl

end Shift

end

/-! ## Injectivity, separation and the resulting finite count -/

namespace Shift

variable {A : Board} {tag : ℕ → ℕ} {r m J L : ℕ} {k : Fin r → Kind}
  {P : Prices} {n : Hist (Fin r) m} (T : Parts A tag k n) (D : Book L P k n)

theorem same {u v : Pattern L n J} (h : ∀ q, row u q = row v q) : u = v := by
  funext j b
  exact Subtype.ext (funext fun t => h (j, b, t))

theorem clear {u : Pattern L n J} {X Y Z : Payload T D J}
    (h : ∀ q, Hits (encode T D u X q) (encode T D u Y q) (encode T D u Z q)) : X = Z := by
  have e : X.1 = Z.1 := by
    funext l
    by_contra ne
    obtain ⟨q, _, hlt⟩ := force T D h l ne
    exact hlt.false
  have eq (j : Fin (J + r)) (b : Fin L) (p : Slot n) :
      readDigit T D X j b p = readDigit T D Z j b p := by
    unfold readDigit
    rw [e]
  apply Prod.ext e
  funext j b i
  apply (T i).free (X.2 j b i) (Y.2 j b i) (Z.2 j b i)
    (fun t => readDigit T D X j b ⟨i, t⟩) (fun t => readDigit T D Y j b ⟨i, t⟩)
    (fun t => read_ok T D X j b ⟨i, t⟩) (fun t => read_ok T D Y j b ⟨i, t⟩)
  intro t
  let a := seats n (u j b)
  have hit : Hits (atSlot T D X j b ⟨i, t⟩) (atSlot T D Y j b ⟨i, t⟩)
      (atSlot T D Z j b ⟨i, t⟩) := by
    simpa only [encode, a, Equiv.apply_symm_apply] using h (j, b, a.symm ⟨i, t⟩)
  simpa only [atSlot, eq] using hit

noncomputable def family (J : ℕ) : Family A (Coords L m r J) where
  Key := Input T D J
  word x := encode T D x.1 x.2
  inside x q := (in_slot T D x.2 _ _ _).1
  sep := by
    rintro ⟨u, X⟩ ⟨v, Y⟩ ⟨w, Z⟩ h
    have e : u = w := by
      apply same
      intro q
      exact Fin.ext (((tag_enc T D u X q).symm.trans
        (congrArg tag (h q).1)).trans (tag_enc T D w Z q))
    subst w
    have f : u = v := same (constant T D h)
    subst v
    exact Prod.ext rfl (clear T D h)

theorem size (J : ℕ) :
    ((family T D J).size : ℝ) =
    ((Fintype.card (Batch n) : ℝ) * Fintype.card (Filling T)) ^ (L * (J + r)) *
      (Fintype.card D.Key : ℝ) ^ J := by
  change (Fintype.card (Input T D J) : ℝ) = _
  unfold Input Payload Pattern
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  rw [mul_pow, ← pow_mul, ← pow_mul]
  ring

theorem mass (v : Fin r → ℝ) (hv : ∀ i, 0 < v i)
    (C : Fin r → ℝ) (hc : ∀ i, 1 ≤ C i)
    (bound : ∀ i, v i ^ (n i).val ≤ C i * (Fintype.card (T i).Key : ℝ)) :
    wt n (fun i => v i * P.value (k i)) ^ L ≤
      (∏ i, C i) ^ L * ((Fintype.card (Filling T) : ℝ) ^ L * Fintype.card D.Key) := by
  have h1 : wt n v ≤ (∏ i, C i) * Fintype.card (Filling T) := by
    unfold Filling wt
    rw [Fintype.card_pi, Nat.cast_prod, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun i _ => (pow_pos (hv i) _).le) (fun i _ => bound i)
  rw [wt_mul, mul_pow, ← mul_assoc, ← mul_pow (∏ i, C i)]
  exact mul_le_mul (pow_le_pow_left₀ (wt_pos _ hv).le h1 L)
    (by rw [← wt_slots]; exact D.size)
    (pow_pos (wt_pos _ (fun i => P.pos (k i))) _).le
    (pow_nonneg (mul_nonneg (prod_nonneg fun i _ => zero_le_one.trans (hc i))
      (by positivity)) _)

end Shift

/-! ## The quotient inequality -/

open Shift

/-- The lower rate v for the inner choices in class i, before counting
the auxiliary digits. The same constant must work at every length. -/
def Offers (A : Board) (tag : ℕ → ℕ) (k : Kind) (i : ℕ) (v : ℝ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ n : ℕ, ∃ T : Tile A tag k i n, v ^ n ≤ c * (Fintype.card T.Key : ℝ)

theorem Offers.mono {A : Board} {tag : ℕ → ℕ} {k : Kind} {i : ℕ} {u v : ℝ}
    (o : Offers A tag k i v) (hu : 0 ≤ u) (h : u ≤ v) : Offers A tag k i u := by
  obtain ⟨C, hC, p⟩ := o
  refine ⟨C, hC, fun n => ?_⟩
  obtain ⟨T, hT⟩ := p n
  exact ⟨T, (pow_le_pow_left₀ hu h _).trans hT⟩

theorem many_batches {u b d : ℝ} (r : ℕ) (hu : 0 < u) (hd : 0 ≤ d)
    (h : u < b * d) :
    ∃ J : ℕ, u ^ (J + r) ≤ b ^ (J + r) * d ^ J := by
  have hb' := pos_of_mul_pos_left (hu.trans h) hd
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt ((u / b) ^ r) ((one_lt_div hu).mpr h)
  rw [div_pow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity), mul_pow] at hJ
  refine ⟨J, ?_⟩
  rw [pow_add, pow_add]
  calc
    _ = u ^ r * u ^ J := mul_comm _ _
    _ ≤ (b ^ J * d ^ J) * b ^ r := hJ.le
    _ = _ := by ring

variable {r : ℕ} {A : Board} {tag : ℕ → ℕ} {u : ℝ}
  {P : Prices} {k : Fin r → Kind} {v w : Fin r → ℝ}

theorem has_book (P : Prices) (a : Aux P) (k : Fin r → Kind) (hu : 0 < u)
    (hw : ∀ i, 0 < w i) (h : u < ∑ i, w i)
    (balance : (∀ i, ¬ demand (k i)) ∨ (∑ i, w i * tilt (k i)) < ∑ i, w i)
    (C : ℝ) (hc : 0 < C) :
    ∃ (m L : ℕ) (n : Hist (Fin r) m), 0 < m ∧ 0 < L ∧ Nonempty (Book L P k n) ∧
      C * u ^ m < (Fintype.card (Batch n) : ℝ) * wt n w := by
  obtain ⟨L, hL, R, hR⟩ := a.supply
  rcases balance with b | b
  · have lt : (∑ _ : Fin r, (0 : ℝ)) < ∑ i, w i := by simpa using hu.trans h
    obtain ⟨m, n, hm, _, hf⟩ := type_exists hu hc (fun _ => le_rfl) h lt
    exact ⟨m, L, n, hm, hL, bundle_exists P (fun i : Slot n => k i.1) a R hR univ
      (.inl (fun i _ => b i.1)), hf⟩
  · obtain ⟨m, n, hm, he, hf⟩ :=
      type_exists hu hc (fun i => (mul_pos (hw i) (tilt_pos (k i))).le) h b
    rw [wt_mul] at he
    have h1 := (mul_lt_iff_lt_one_right (wt_pos n hw)).mp he
    rw [← wt_slots] at h1
    exact ⟨m, L, n, hm, hL, bundle_exists P (fun i : Slot n => k i.1) a R hR univ (.inr h1), hf⟩

/-- A weighted sum rule, allowing digit codes shared across ordered classes. -/
theorem paySum (P : Prices) (a : Aux P) (k : Fin r → Kind) (v : Fin r → ℝ)
    (ha : A.valid (0, 0)) (hr : 0 < r) (hv : ∀ i, 0 < v i)
    (o : ∀ i, Offers A tag (k i) i.val (v i)) (hu : 1 ≤ u)
    (h : u < ∑ i, v i * P.value (k i))
    (balance : (∀ i, ¬ demand (k i)) ∨
      (∑ i, v i * P.value (k i) * tilt (k i)) < ∑ i, v i * P.value (k i)) :
    Pays A u := by
  classical
  choose C hc generate using o
  have hp := zero_lt_one.trans_le hu
  have hc' : 0 < ∏ i, C i := prod_pos fun i _ => zero_lt_one.trans_le (hc i)
  obtain ⟨m, L, n, hm, hL, ⟨D⟩, hf⟩ := has_book P a k hp
    (fun i => mul_pos (hv i) (P.pos (k i))) h balance _ hc'
  choose T hT using fun i => generate i (n i).val
  let b := (Fintype.card (Batch n) : ℝ) * Fintype.card (Filling T)
  let d := (Fintype.card D.Key : ℝ)
  have h1 : (u ^ m) ^ L < b ^ L * d := by
    apply lt_of_mul_lt_mul_left _ (pow_pos hc' L).le
    rw [← mul_pow]
    refine (pow_lt_pow_left₀ hf (by positivity) (Nat.ne_of_gt hL)).trans_le ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (mass T D v hv C hc hT) (by positivity)).trans_eq ?_
    unfold b d
    ring
  obtain ⟨J, hJ⟩ := many_batches r (by positivity)
    (by unfold d; positivity) h1
  apply Pays.block ha hu _ (family T D J)
  · rw [size]
    simp only [Coords, Fintype.card_prod, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, ← pow_mul] at hJ
    rw [show (J + r) * (L * m) = m * (L * (J + r)) by ring]
    exact hJ
  · simp only [Coords, Fintype.card_prod, Fintype.card_fin]
    positivity

end Z4ThreeTerm.Rec
