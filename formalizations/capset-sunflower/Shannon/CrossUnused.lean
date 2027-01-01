module

public import Shannon.CrossBoard

@[expose] public section

/-!
# Averaging the unused activation row

Each of the two single tests reads only its own activation row.
Translated draws give the same group of words. At a flag which
has reached both tests the other row is uniform on the remaining
upper space. In the joint test both rows are already active there.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Cross
open Tensor Target Flags Axial Twin
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] {A B : Rows E} {X : Flag E} {d i j n r : ℕ}

private lemma route_eq (h : ∀ i < r + 1, A i = B i) (e : A (r + 1 + d) = B (r + 1 + d)) :
    route (late (flagOne d)) r A X ↔ route (late (flagOne d)) r B X := by
  induction r generalizing A B X with
  | zero =>
    rw [Nat.add_comm 1] at e
    change hit (A (d + 1)) (cut (A 0) X).2 ↔ hit (B (d + 1)) (cut (B 0) X).2
    rw [e, h 0 (by omega)]
  | succ r ih =>
    rw [route, route, h 0 (by omega)]
    rw [Nat.add_right_comm (r + 1) 1 d] at e
    exact or_congr_right <| and_congr_right fun _ =>
      ih (A := next A) (B := next B) (fun i hi => h (i + 1) (by omega)) e

private lemma pick_eq (h : ∀ i < r + 3, A i = B i) (e : A (r + 3 + d) = B (r + 3 + d)) :
    pick (markOne d) r A X ↔ pick (markOne d) r B X := by
  induction r generalizing A B X with
  | zero =>
    rw [Nat.add_comm (0 + 3)] at e
    let p (a b c t : Form E) := Twin.one a b X ∧
      front t (cut c (cut b (cut a X)))
    change p (A 0) (A 1) (A 2) (A (d + 3)) ↔ p (B 0) (B 1) (B 2) (B (d + 3))
    rw [e, h 0 (by omega), h 1 (by omega), h 2 (by omega)]
  | succ r ih =>
    unfold pick
    rw [steps, steps, h 0 (by omega)]
    rw [show r + 1 + 3 + d = r + 3 + d + 1 by omega] at e
    exact and_congr_right fun _ =>
      ih (A := next A) (B := next B) (fun i hi => h (i + 1) (by omega)) e

def shiftRow (i : ℕ) (A : Draw E n) (b : Form E) : Draw E n :=
  A + fun t => if t.val = i then b else 0

lemma shift_eq (A : Draw E n) (b : Form E) (p : i ≠ j) :
    read (shiftRow j A b) i = read A i := by
  by_cases hi : i < n <;> simp [shiftRow, read, hi, p]

lemma shift_at (A : Draw E n) (b : Form E) (p : j < n) :
    read (shiftRow j A b) j = read A j + b := by
  simp [read, shiftRow, p]

variable [Finite E]

lemma shift_mean (f : Draw E n → ℝ) (j : ℕ) :
    (𝔼 A, 𝔼 b, f (shiftRow j A b)) = 𝔼 A, f A := by
  rw [Finset.expect_comm]
  rw [← Fintype.expect_const (ι := Form E) (𝔼 A, f A)]
  exact mean_eq fun b => Fintype.expect_equiv
    (Equiv.addRight (fun t : Fin n => if t.val = j then b else 0))
    (fun A => f (shiftRow j A b)) f (fun _ => rfl)

lemma shift_prob (A : Draw E n) (X : Flag E) (hd : r + 3 + j < n)
    (dim : 8 + r ≤ Module.finrank F X.2) :
    (𝔼 b, ind (¬hit (read (shiftRow (r + 3 + j) A b) (r + 3 + j))
      (residual (r + 3) (read (shiftRow (r + 3 + j) A b)) X))) ≤ 1 / 32 := by
  let U := residual (r + 3) (read A) X
  have dk : 5 ≤ Module.finrank F U := residual_rank (by omega)
  have eq (b : Form E) : residual (r + 3) (read (shiftRow (r + 3 + j) A b)) X = U :=
    residual_eq (fun i hi => shift_eq A b (by omega))
  simp_rw [eq, shift_at _ _ hd]
  rw [Fintype.expect_equiv (Equiv.addLeft (read A (r + 3 + j)))
    (fun b => ind (¬hit (read A (r + 3 + j) + b) U)) (fun b => ind (¬hit b U))
    (fun _ => rfl), prob_miss (rfl : Module.finrank F U = _)]
  exact one_div_le_one_div_of_le (by norm_num)
    (le_trans (by norm_num : (32 : ℝ) ≤ 2 ^ 5) (pow_le_pow_right₀ (by norm_num) dk))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : Word ι}
attribute [local instance high] choiceEq
variable {V : Global cap} {a : Fin 3} {w : Word ι → ℝ}

lemma group_eq (A : Draw (Ambient ι 4) n) (b : Form (Ambient ι 4)) (h : j ≠ d) :
    group a (read (shiftRow (r + 3 + j) A b)) r (flagOne d) (markOne d) =
      group a (read A) r (flagOne d) (markOne d) := by
  ext x
  have p (i : ℕ) (q : i < r + 3) := shift_eq A b (i := i) (j := r + 3 + j) (by omega)
  have e := shift_eq A b (i := r + 3 + d) (j := r + 3 + j) (by omega)
  simp only [Twin.mem, route_eq (r := r + 2) p e, pick_eq p e]

variable (u : Axial.Contact V)

def raised (w : Word ι → ℝ) (a : Fin 3) (A : Rows (Ambient ι 4)) (r : ℕ) :=
  bid (chart 4) (flags a r) (r + 2) A (fun x => u.x * w x) (boost u)

def shield (w : Word ι → ℝ) (A : Rows (Ambient ι 4)) (x : Word ι) :=
  if single x ∧ ¬guarded A x then w x else u.x * w x

omit [DecidableEq ι] in
lemma shield_ge (hw : ∀ i, 0 ≤ w i) (A : Rows (Ambient ι 4)) (x : Word ι) :
    u.x * w x ≤ shield u w A x := by
  unfold shield
  split
  · exact mul_le_of_le_one_left (hw x) u.x_le
  exact le_rfl

omit [DecidableEq ι] in
lemma shield_pos (hw : ∀ i, 0 ≤ w i) (A : Rows (Ambient ι 4)) (x : Word ι) :
    0 ≤ shield u w A x :=
  (mul_nonneg u.xp.le (hw x)).trans (shield_ge u hw A x)

private lemma boost_mul (t : ℝ) :
    (1 + boost u) * (u.x * t) = (31 / 32 + u.x / 32) * t := by
  have := u.xp
  unfold boost
  field_simp
  ring

omit [Finite E] in
private lemma transfer (h : ∀ i < r, A i = B i) (s : steps (fun _ _ => True) r A X) :
    steps (fun _ _ => True) r B X := by
  induction r generalizing A B X with
  | zero => exact trivial
  | succ r ih =>
    rw [steps, ← h 0 (by omega)]
    exact ⟨s.1, ih (A := next A) (B := next B) (fun i hi => h (i + 1) (by omega)) s.2⟩

lemma mean_single (hw : ∀ i, 0 ≤ w i) (A : Draw (Ambient ι 4) n)
    (hj : j ≤ 1) (hd : d ≤ 1) (hdj : j ≠ d) (hn : Fintype.card ι + 6 ≤ n)
    (hx : x ∈ group a (read A) r (flagOne d) (markOne d)) :
    raised u w a (read A) r x ≤ 𝔼 b, shield u w (read (shiftRow (r + 3 + j) A b)) x := by
  unfold raised bid
  split
  case isFalse => exact le_trans (Fintype.expect_const _).symm.le (mean_le fun b =>
    shield_ge u hw _ _)
  rename_i h
  obtain ⟨hx', _, hr⟩ := in_flags.mp h.1
  change (up x).val = r at hr
  have t := (up x).isLt
  have p := shift_prob A (chart 4 x) (by omega : r + 3 + j < n) (by rw [upper_dim hx', hr])
  let U (b) := read (shiftRow (r + 3 + j) A b)
  let f (b) := ¬hit (U b (r + 3 + j)) (residual (r + 3) (U b) (chart 4 x))
  rw [boost_mul]
  refine le_trans (b := 𝔼 b, (w x - (1 - u.x) * w x * ind (f b))) ?_ (mean_le ?_)
  · rw [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect]
    have e := mul_le_mul_of_nonneg_left p
      (mul_nonneg (sub_nonneg.mpr u.x_le) (hw x))
    linarith only [e]
  intro b
  by_cases z : f b
  · rw [show ind (f b) = 1 by simp [ind, z], mul_one]
    exact le_trans (le_of_eq (by ring)) (shield_ge u hw _ _)
  have g : x ∈ group a (U b) r (flagOne d) (markOne d) := (group_eq A b hdj).symm ▸ hx
  obtain ⟨_, _, q⟩ := (Twin.mem.mp g).2.resolve_right (fun y => clash y.1 hx')
  have s := transfer (B := U b) (fun i hi => (shift_eq A b (by omega)).symm) h.2
  have e := active_last (j := d) (fun _ _ t => t) (nested 4 x) s q
  have free : ¬guarded (U b) x := by
    rw [guarded, hr, not_or, shadow_iff (r := r + 3), not_or]
    refine ⟨steps_free (nested 4 x) s, ?_⟩
    unfold f at z
    interval_cases d <;> interval_cases j <;> first | contradiction | exact ⟨not_not.mpr e, z⟩ |
      exact ⟨z, not_not.mpr e⟩
  rw [show ind (f b) = 0 by simp [ind, z], mul_zero, sub_zero, shield, ite_eq_left ⟨hx', free⟩]

lemma both_single (hw : ∀ i, 0 ≤ w i) (A : Rows (Ambient ι 4))
    (hx : x ∈ group a A r flagTwo markTwo) : raised u w a A r x ≤ shield u w A x := by
  unfold raised bid
  split
  case isFalse => exact shield_ge u hw A x
  rename_i h
  obtain ⟨hx', _, hr⟩ := in_flags.mp h.1
  change (up x).val = r at hr
  obtain ⟨_, _, q⟩ := (Twin.mem.mp hx).2.resolve_right (fun y => clash y.1 hx')
  have free : ¬guarded A x := by
    rw [guarded, hr, not_or, shadow_iff (r := r + 3), not_or]
    exact ⟨steps_free (nested 4 x) h.2,
      not_not.mpr (active_last (j := 0) (fun _ _ t => t.1) (nested 4 x) h.2 q),
      not_not.mpr (active_last (j := 1) (fun _ _ t => t.2) (nested 4 x) h.2 q)⟩
  rw [boost_mul, shield, ite_eq_left ⟨hx', free⟩]
  exact mul_le_of_le_one_left (hw x) (by linarith [u.x_le])

private lemma single_cost (hw : ∀ i, 0 ≤ w i) (hj : j ≤ 1) (hd : d ≤ 1) (hdj : j ≠ d)
    (hn : Fintype.card ι + 6 ≤ n) :
    (𝔼 A : Draw (Ambient ι 4) n,
      cost V (words ι) (raised u w a (read A) r) (group a (read A) r (flagOne d) (markOne d))) ≤
    𝔼 A : Draw (Ambient ι 4) n, cost V (words ι) (shield u w (read A))
      (group a (read A) r (flagOne d) (markOne d)) := by
  let B (A : Draw (Ambient ι 4) n) := group a (read A) r (flagOne d) (markOne d)
  let W (A : Draw (Ambient ι 4) n) := shield u w (read A)
  rw [← shift_mean (fun A => cost V (words ι) (W A) (B A)) (r + 3 + j)]
  apply mean_le
  intro A
  have e (b) : B (shiftRow (r + 3 + j) A b) = B A := group_eq A b hdj
  simp_rw [e]
  cases isEmpty_or_nonempty ↥(B A) with
  | inl z =>
    have q : B A = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => z.false ⟨i, hi⟩
    change cost V (words ι) (raised u w a (read A) r) (B A) ≤ _
    rw [q]
    simp only [cost, Model.price]
    simp
  | inr z =>
    let f (b : Form (Ambient ι 4)) (i : B A) := W (shiftRow (r + 3 + j) A b) i.val
    have hp (b) (i : B A) : 0 ≤ f b i := shield_pos u hw _ _
    refine le_trans ?_ (price_mean V (block (words ι) (B A)) f hp)
    exact (block (words ι) (B A)).mono V (fun i => mean_nonneg _ fun b => hp b i)
      (fun i => mean_single u hw A hj hd hdj hn i.property)

lemma reward_safe (hw : ∀ i, 0 ≤ w i) (hn : Fintype.card ι + 6 ≤ n) :
    (𝔼 A : Draw (Ambient ι 4) n, reward V (raised u w a (read A) r) a (read A) r) ≤
    𝔼 A : Draw (Ambient ι 4) n, reward V (shield u w (read A)) a (read A) r := by
  have t₀ := single_cost (a := a) (r := r) u hw (j := 1) (d := 0) le_rfl (by decide) (by decide) hn
  have t₁ := single_cost (a := a) (r := r) u hw (j := 0) (d := 1) (by decide) le_rfl (by decide) hn
  simp only [reward, mix, Finset.expect_add_distrib, ← Finset.mul_expect]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left t₀ (by norm_num))
    (mul_le_mul_of_nonneg_left t₁ (by norm_num))) (mul_le_mul_of_nonneg_left
      (mean_le ?_) (by norm_num))
  intro A
  cases isEmpty_or_nonempty ↥(group a (read A) r flagTwo markTwo) with
  | inl z =>
    have q : group a (read A) r flagTwo markTwo = ∅ :=
      Finset.eq_empty_of_forall_notMem fun i hi => z.false ⟨i, hi⟩
    rw [q]
    simp [cost, Model.price]
  | inr z =>
    exact (block _ _).mono V (fun i => shield_pos u hw (read A) i.val)
      (fun i => both_single u hw (read A) i.property)

end Shannon.Layer.Active.Chain.Cross
