module

public import Shannon.CrossColumns

@[expose] public section

/-!
# Compatibility of the two insertion tests

The two insertion tests now act on overlapping sets of coordinates.
Their restrictions must agree on the overlap. We record which
subspaces are tested and show how the two possible incidences
with a word containing one exception constrain these tests.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Cross
open Tensor Target Flags Axial
open scoped Classical BigOperators

open Twin

attribute [local instance high] choiceEq
variable {n r : ℕ}

variable {E : Type} [AddCommGroup E] [Module F E] {A : Rows E} {X Y : Flag E}

/-- Allow a redundant row anywhere in the common prefix. -/
def shadow : ℕ → Test E
  | 0, A, X => ¬hit (A 0) X.1 ∨ ¬hit (A 1) X.1
  | r + 1, A, X => shadow r (next A) (cut (A 0) X)

def qualify (r : ℕ) := steps (fun A (X : Flag E) => Twin.one (A 0) (A 1) X) r

def upper (X : Flag E) : Flag E := (X.2, X.2)

lemma shadow.down (h : shadow r A X) (e : Y.1 ≤ X.1) : shadow r A Y := by
  induction r generalizing X Y A with
  | zero =>
    rw [shadow] at *
    exact h.imp (fun b y => b (y.mono e)) (fun b y => b (y.mono e))
  | succ r ih => exact ih h (inf_le_inf_right _ e)

lemma shadow.pick {Q : Test E} (h : Twin.pick Q r A X) : shadow r A X := by
  induction r generalizing X A with
  | zero =>
    rw [shadow]
    exact h.1.imp And.left And.right
  | succ r ih => exact ih h.2

lemma qualify.missed (h : qualify r A X) : shadow r A X := by
  induction r generalizing X A with
  | zero =>
    rw [shadow]
    exact (show Twin.one (A 0) (A 1) X from h).imp And.left And.right
  | succ r ih => exact ih h.2

private lemma extend {a b : Form E} {L U : Space E} (e : L ≤ U)
    (ha : hit a L) (hb : ¬hit b L) (hu : ¬hit b (U ⊓ a.ker)) : ¬hit b U := by
  obtain ⟨x, hx, ex⟩ := hit_iff.mp ha
  intro h
  obtain ⟨y, hy, ey⟩ := hit_iff.mp h
  have hz : y + a y • x ∈ U ⊓ a.ker :=
    ⟨U.add_mem hy (U.smul_mem _ (e hx)), by
      change a (y + a y • x) = 0
      rw [map_add, map_smul, ex, smul_eq_mul, mul_one, double]⟩
  have f : b (y + a y • x) = 0 := miss hu hz
  rw [map_add, map_smul, show b x = 0 from miss hb hx, smul_zero, add_zero] at f
  exact zero_ne_one (f.symm.trans ey)

lemma qualify.neighbor {P : Test E} (h : qualify r A X) (e : X.1 = Y.1)
    (p : Y.1 ≤ Y.2) (u : route P (r + 2) A Y) : shadow r A (upper Y) := by
  induction r generalizing A X Y with
  | zero =>
    have q : Twin.one (A 0) (A 1) X := h
    rw [shadow]
    rw [route] at u
    rcases u with t | ⟨t, u⟩
    · exact .inl t
    rw [route] at u
    have r : ¬hit (A 1) Y.1 := by
      rw [← e]
      exact (q.resolve_left fun b => b.1 (e.symm ▸ t)).2
    exact .inr (extend p t r (u.resolve_right (fun b => r (b.1.mono inf_le_left))))
  | succ r ih =>
    rw [route] at u
    have a : hit (A 0) Y.1 := e ▸ h.1
    exact ih (Y := cut (A 0) Y) h.2 (congrArg (· ⊓ (A 0).ker) e) (inf_le_inf_right _ p)
      (u.resolve_left (fun v => v (a.mono p))).2

variable [Finite E]

/-! ## Agreement of the two insertion tests on overlapping supports -/

def firm (r : ℕ) (A : Rows E) (X : Flag E) := qualify r A X ∧ qualify r A (upper X)

omit [Finite E] in
lemma firm.first (p : firm (r + 1) A X) :
    hit (A 0) X.1 ∧ firm r (next A) (cut (A 0) X) := ⟨p.1.1, p.1.2, p.2.2⟩

omit [Finite E] in
lemma firm.last (p : firm 0 A X) (h : X.1 ≤ X.2) :
    (¬hit (A 0) X.2 ∧ hit (A 1) X.1) ∨ (hit (A 0) X.1 ∧ ¬hit (A 1) X.2) := by
  rcases (show Twin.one (A 0) (A 1) X from p.1) with b | b
  · exact .inl ⟨((show Twin.one _ _ _ from p.2).resolve_right
      (fun z => z.2 (b.2.mono h))).1, b.2⟩
  exact .inr ⟨b.1, ((show Twin.one _ _ _ from p.2).resolve_left
      (fun z => z.1 (b.1.mono h))).2⟩

omit [Finite E] in
lemma firm.join (p : firm r A X) (q : firm r A Y)
    (h : X.1 ≤ X.2) (l : Y.1 ≤ Y.2) (u : X.1 ≤ Y.2) :
    shadow r A (X.2 ⊔ Y.2, X.2 ⊔ Y.2) := by
  induction r generalizing X Y A with
  | zero =>
    rw [shadow]
    rcases p.last h with p | p
    · exact .inl (show ¬hit (A 0) (X.2 ⊔ Y.2) from fun c =>
        c (sup_le (miss p.1) (miss ((q.last l).resolve_right fun t => t.2 (p.2.mono u)).1)))
    exact .inr (show ¬hit (A 1) (X.2 ⊔ Y.2) from fun c =>
      c (sup_le (miss p.2) (miss ((q.last l).resolve_left fun t => t.1 (p.1.mono u)).2)))
  | succ r ih =>
    let W := (X.2 ⊔ Y.2, X.2 ⊔ Y.2)
    have below : Below W X (X.1, Y.2) := ⟨rfl, rfl, h, u⟩
    have t := (below.cut p.first.1).span
    rw [shadow]
    exact (ih p.first.2 q.first.2 (inf_le_inf_right _ h) (inf_le_inf_right _ l)
      (inf_le_inf_right _ u)).down t.ge

lemma firm.zero (h : X.1 ≤ X.2) (d : Module.finrank F X.1 = 5) (e : Module.finrank F X.2 = 7)
    (hn : 1 < n) :
    (𝔼 A : Draw E n, ind (firm 0 (read A) X)) = 31 / 2048 := by
  let L (a b : Form E) := ind (Twin.one a b X ∧ Twin.one a b (upper X))
  have eq (a b : Form E) :
      L a b = ind (¬hit a X.2) * ind (hit b X.1) + ind (hit a X.1) * ind (¬hit b X.2) := by
    rw [← ind_and, ← ind_and]
    have ha : hit a X.1 → hit a X.2 := fun p => p.mono h
    have hb : hit b X.1 → hit b X.2 := fun p => p.mono h
    unfold L Twin.one upper
    dsimp
    by_cases pa : hit a X.1 <;> by_cases pb : hit b X.1 <;>
      by_cases qa : hit a X.2 <;> by_cases qb : hit b X.2 <;> simp_all [ind]
  refine (mean_two hn L).trans ?_
  simp_rw [eq, Finset.expect_add_distrib, ← Fintype.expect_mul_expect, prob_hit d, prob_miss e]
  norm_num

lemma firm.chance (h : X.1 ≤ X.2) (d : Module.finrank F X.1 = 5 + r)
    (e : Module.finrank F X.2 = 7 + r) (hn : r + 1 < n) :
    (𝔼 A : Draw E n, ind (firm r (read A) X)) =
      31 / 2048 * (if r = 0 then 1 else product 6 (r - 1)) := by
  induction r generalizing n X with
  | zero => simpa using firm.zero h d e hn
  | succ r ih =>
    obtain _|n := n
    · omega
    rw [first_row n (fun A => ind (firm (r + 1) A X))]
    have eq (a : Form E) :
        (𝔼 B : Draw E n, ind (firm (r + 1) (prepend a (read B)) X)) =
        ind (hit a X.1) * (31 / 2048 * (if r = 0 then 1 else product 6 (r - 1))) := by
      change (𝔼 B : Draw E n, ind ((hit a X.1 ∧ qualify r (read B) (cut a X)) ∧
        hit a X.2 ∧ qualify r (read B) (upper (cut a X)))) = _
      by_cases ha : hit a X.1
      · simp only [ha, ha.mono h, true_and]
        have v := ih (X := cut a X) (inf_le_inf_right _ h) (rank_cut ha d)
          (rank_cut (ha.mono h) e) (by omega : r + 1 < n)
        rw [show ind True = 1 by simp [ind], one_mul]
        exact v
      · simp [ind, ha]
    simp_rw [eq, ← Finset.expect_mul, prob_hit d]
    cases r with
    | zero => norm_num [product, dyad]
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, product]
      rw [show 6 + r + 1 = 5 + (r + 1) + 1 by omega]
      unfold dyad
      ring

lemma firm.prob (h : X.1 ≤ X.2) (d : Module.finrank F X.1 = 5 + r)
    (e : Module.finrank F X.2 = 7 + r) (hn : r + 1 < n) :
    961 / 65536 ≤ 𝔼 A : Draw E n, ind (firm r (read A) X) := by
  rw [firm.chance h d e hn]
  have lo : (31 : ℝ) / 32 ≤ if r = 0 then (1 : ℝ) else product 6 (r - 1) := by
    split
    · norm_num
    have a := product_lower 6 (r - 1)
    rw [show dyad 6 = 1 / 64 from by norm_num [dyad]] at a
    linarith only [a, dyad_pos (6 + (r - 1))]
  linarith only [lo]

/-! ## The two possible shadows of an ordinary flag -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y z : Word ι}

variable {j : ℕ}

variable {A : Rows (Ambient ι j)}

def guarded (A : Rows (Ambient ι j)) (z : Word ι) :=
  shadow (up z).val A (upper (chart j z)) ∨ shadow ((up z).val + 3) A (upper (chart j z))

omit [DecidableEq ι] in
lemma subspace (h : support x ⊆ support y) (j : ℕ) : (chart j x).2 ≤ (chart j y).2 := by
  intro v hv i hi
  apply hv
  intro c
  apply hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
  cases i with
  | inl i => exact (Finset.mem_filter.mp (h (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, (Finset.mem_filter.mp c).2⟩))).2
  | inr i => simp [pad]

omit [DecidableEq ι] in
lemma nested (j : ℕ) (x : Word ι) : (chart j x).1 ≤ (chart j x).2 := by
  exact contained (fun i hi => by simp [support, (Finset.mem_filter.mp hi).2]) j

omit [DecidableEq ι] in
lemma union (e : (words ι).H x y z) (j : ℕ) :
    (chart j z).2 ≤ (chart j x).2 ⊔ (chart j y).2 := by
  intro v hv
  let u : Ambient ι j := fun i => if pad j x i = 0 then 0 else v i
  have p : u ∈ (chart j x).2 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [u, hi]
  refine Submodule.mem_sup.mpr ⟨u, p, v - u, ?_, by abel⟩
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
  simp only [Pi.sub_apply, u]
  split
  next h =>
    have a : pad j z i = 0 := by
      cases i with
      | inl k =>
        simp only [pad] at h hi ⊢
        exact (show ∀ a b c : Fin 3, C3 a b c → a = 0 → b = 0 → c = 0 by
          unfold C3; decide) _ _ _ (e k) h hi
      | inr k => simp [pad] at hi
    simp [hv i (by simp [a])]
  exact sub_self _

lemma double_pair (hx : twice x) (hy : twice y) (hz : single z)
    (h : (words ι).H x y z) (e : res x = res y) (f : res x = res z)
    (p : firm (rank x) A (chart j x)) (q : firm (rank y) A (chart j y))
    (le : rank y ≤ rank x) : guarded A z := by
  obtain ⟨u, v⟩ := cases_two hx hy hz h e f le
  have t : shadow (rank x) A (upper (chart j z)) := by
    rcases v with r | r
    · rw [r] at q
      rcases overlap hz h with a | a
      · exact (p.join q (nested _ _) (nested _ _) (contained a j)).down (union h j)
      exact (q.join p (nested _ _) (nested _ _) (contained a j)).down (union (swap h) j)
    exact p.2.missed.down ((union h j).trans (sup_le le_rfl (subspace r j)))
  rcases u with a | a
  · exact Or.inl (by rw [← a]; exact t)
  · exact Or.inr (by rw [← a]; exact t)

lemma one_pair (hx : twice x) (hy : binary y) (hz : single z)
    (h : (words ι).H x y z) (e : res x = res y) (f : res x = res z)
    (p : firm (rank x) A (chart j x)) {P : Test (Ambient ι j)}
    (pr : route P ((up z).val + 2) A (chart j z)) : guarded A z := by
  rcases cases_one hx hy hz h e f with ⟨u, v⟩ | ⟨u, v⟩
  · right
    rw [← u]
    exact p.2.missed.down (subspace v j)
  left
  rw [← u] at pr ⊢
  exact p.2.neighbor (same v j).symm (nested _ _) pr

end Shannon.Layer.Active.Chain.Cross
