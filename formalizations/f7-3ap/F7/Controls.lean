module

public import F7.Groups

/-!
# Passing a zero-sum test to the next control

A control writes two digits, spends its charge on the current group,
and scales the next group. At a proper earliest midpoint, the remaining
three words would have to sum to zero with total budget below 55.
Conversely, a zero sum already spends 47 on the six members, so control
charges totalling less than 8 must pass the same test to the next group.
-/

@[expose] public section
namespace Shannon.Seven.Control
open Market E

def ids := List.range controls.length
def cmd (i : ℕ) := controls[i]?.getD default
def pt (i : ℕ) : F × F := ((cmd i).1 - 5, (cmd i).2.1)
def sign (i : ℕ) := (cmd i).2.2.1
def budget (i : ℕ) := (cmd i).2.2.2.1
def charge (i : ℕ) := (cmd i).2.2.2.2

lemma bounds {i : ℕ} (hi : i ∈ ids) :
    sign i ≠ 0 ∧ 16 ≤ budget i ∧ budget i ≤ 20 ∧ charge i ≤ 4 := by
  have h : ids.all fun k => decide (sign k ≠ 0 ∧ 16 ≤ budget k ∧ budget k ≤ 20 ∧ charge k ≤ 4) := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h i hi)

set_option maxHeartbeats 8000000 in
private theorem checks :
    ids.all fun i => ids.all fun j => ids.all fun k =>
      decide ((j ≤ i → j ≤ k → pt i + pt k = pt j + pt j →
        i = j ∧ j = k ∨ (sign i = -2 * sign j ∧ sign i = sign k ∧
          budget i + budget j + budget k < 55)) ∧
        (charge i + charge j + charge k < 8 → pt i + pt j + pt k = 0 →
          sign i = sign j ∧ sign i = sign k ∧ budget i + budget j + budget k < 55)) := by
  decide +kernel

lemma test {i j k : ℕ} (hi : i ∈ ids) (hj : j ∈ ids) (hk : k ∈ ids) :
    (j ≤ i → j ≤ k → ap (pt i) (pt j) (pt k) →
        i = j ∧ j = k ∨ (sign i = -2 * sign j ∧ sign i = sign k ∧
          budget i + budget j + budget k < 55)) ∧
    (charge i + charge j + charge k < 8 → ZeroSum (pt i) (pt j) (pt k) →
        sign i = sign j ∧ sign i = sign k ∧ budget i + budget j + budget k < 55) := by
  have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp checks i hi) j hj) k hk)
  exact ⟨fun h h' e => t.1 h h' (Prod.ext e.1 e.2),
    fun h e => t.2 h (Prod.ext e.1 e.2)⟩

def allowed (h : ℕ) := ids.filter fun i => decide (charge i ≤ h)

lemma usable {h i : ℕ} (hi : i ∈ allowed h) : i ∈ ids ∧ charge i ≤ h :=
  ⟨(List.mem_filter.mp hi).1, of_decide_eq_true (List.mem_filter.mp hi).2⟩

variable {M : Market} (P : Family M)

abbrev Space := (F × F) × (group M 5).A × P.A

def block (h i : ℕ) : Set (Space P) :=
  {pt i} ×ˢ (group M 5).part (h - charge i) ×ˢ (dil (sign i) '' P.part (budget i))

def link : Family M where
  A := Space P
  space := (Set.univ : Set F) ×ˢ (Set.univ : Set F) |>.prod ((group M 5).space ×ˢ P.space)
  stable c hc x hx :=
    ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, (group M 5).stable _ hc _ hx.2.1,
      P.stable _ hc _ hx.2.2⟩
  part h := {x | ∃ i ∈ allowed h, x ∈ block P h i}
  sub h x := by
    rintro ⟨i, hi, _, hq, w, hw, eq⟩
    exact ⟨⟨Set.mem_univ _, Set.mem_univ _⟩, (group M 5).sub _ hq,
      eq ▸ P.stable _ (bounds (usable hi).1).1 w (P.sub _ hw)⟩

variable {P}

lemma safe (hp : P.Safe 55) : (link P).Safe 55 := by
  rintro a b c x y z ⟨i, hi, hx, hu, u, hu', eu⟩ ⟨j, hj, hy, hv, v, hv', ev⟩
    ⟨k, hk, hz, hw, w, hw', ew⟩ e
  obtain ⟨hi, si⟩ := usable hi
  obtain ⟨hj, sj⟩ := usable hj
  obtain ⟨hk, sk⟩ := usable hk
  have members := group_safe M 5 hu hv hw e.2.1
  by_contra! small
  have eq := (test hi hj hk).2 (by omega)
    (show ZeroSum (pt i) (pt j) (pt k) by
      rw [← Set.mem_singleton_iff.mp hx, ← Set.mem_singleton_iff.mp hy,
        ← Set.mem_singleton_iff.mp hz]
      exact e.1)
  have rest : ZeroSum (dil (sign i) u) (dil (sign j) v) (dil (sign k) w) := by
    rw [eu, ev, ew]; exact e.2.2
  rw [← eq.1, ← eq.2.1] at rest
  exact eq.2.2.not_ge (hp hu' hv' hw' (Signed.pull (bounds hi).1 rest))

lemma agree (hp : P.Safe 55) {h i j k : ℕ} (hi : i ∈ allowed h) (hj : j ∈ allowed h)
    (hk : k ∈ allowed h) (hij : j ≤ i) (hjk : j ≤ k) {x y z : Space P}
    (hx : x ∈ block P h i) (hy : y ∈ block P h j) (hz : z ∈ block P h k)
    (e : ap x y z) : i = j ∧ j = k := by
  have c := (test (usable hi).1 (usable hj).1 (usable hk).1).1 hij hjk
    (show ap (pt i) (pt j) (pt k) by
      rw [← Set.mem_singleton_iff.mp hx.1, ← Set.mem_singleton_iff.mp hy.1,
        ← Set.mem_singleton_iff.mp hz.1]
      exact e.1)
  rcases c with c | ⟨h1, h2, h3⟩
  · exact c
  obtain ⟨u, hu, eu⟩ := hx.2.2
  obtain ⟨v, hv, ev⟩ := hy.2.2
  obtain ⟨w, hw, ew⟩ := hz.2.2
  have rest : ap (dil (sign i) u) (dil (sign j) v) (dil (sign k) w) := by
    rw [eu, ev, ew]; exact e.2.2
  rw [← h2] at rest
  exact (h3.not_ge (hp hu hv hw (Signed.transfer (bounds (usable hi).1).1 h1 rest))).elim

variable (P)

lemma space_value :
    M.price (link P).space =
      M.price (Set.univ : Set F) ^ 2 * (M.price (state 8) ^ 6 * M.price P.space) := by
  change M.price (((Set.univ : Set F) ×ˢ (Set.univ : Set F)) ×ˢ
    ((group M 5).space ×ˢ P.space)) = _
  rw [M.product, M.product, M.product, group_space, sq]

def coefficient (h i : ℕ) := digits 2 * groupPay 5 (h - charge i)

lemma block_price (X : ℕ → ℝ) {h i : ℕ} (hi : i ∈ allowed h) :
    (coefficient h i).eval (prices M X) * M.price (P.part (budget i)) ≤ M.price (block P h i) := by
  have tail : M.price (P.part (budget i)) ≤ M.price (dil (sign i) '' P.part (budget i)) := by
    have hm := M.map (s := P.part (budget i)) (t := dil (sign i) '' P.part (budget i))
      (dil (sign i)) 0 (fun x hx => ⟨x, hx, rfl⟩)
      (fun _ _ _ _ _ _ => Signed.cancel (bounds (usable hi).1).1)
      (by intros; simp [Signed.length])
    simpa using hm
  rw [block, M.product, M.product, M.singleton, coefficient, eval_mul, eval_digits, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (group_price M X _ _) tail (M.nonneg _) (M.nonneg _)) (pow_pos δ_pos _).le

noncomputable def step (v Y : ℕ → ℝ) (h : ℕ) :=
  ((allowed h).map fun i => (coefficient h i).eval v * Y (budget i)).sum

variable {P}

lemma step_le (hp : P.Safe 55) (X : ℕ → ℝ) (h : ℕ) :
    step (prices M X) (fun i => M.price (P.part i)) h ≤ M.price ((link P).part h) := by
  refine M.ordered id (block P h) (List.nodup_range.filter _)
    (fun i hi _ hx => ⟨i, hi, hx⟩) (fun _ hi => block_price P X hi) ?_
  exact fun _ hi _ hj _ hk a b _ hx _ hy _ hz => agree hp hi hj hk a b hx hy hz

end Shannon.Seven.Control
