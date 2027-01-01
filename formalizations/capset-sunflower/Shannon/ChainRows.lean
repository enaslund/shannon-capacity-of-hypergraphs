module

public import Shannon.MarkedGates
public import Shannon.ShortArms

@[expose] public section

/-!
# Random rows and cuts at neighboring ranks

All ranks use prefixes of the same list of linear forms. Extend it by
zero so the geometry can be stated without reference to its length.
`first_row` separates the first random form from the remaining list.

A uniform form vanishes on a fixed d-dimensional subspace with
probability 2⁻ᵈ. Thus `product j r` is the probability of hitting
at every dimension from j + r down to j in a sequence of cuts.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain
open Tensor Target Flags Axial
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {n : ℕ}

abbrev Rows (E : Type) [AddCommGroup E] [Module F E] := ℕ → Form E
abbrev Draw (E : Type) [AddCommGroup E] [Module F E] (n : ℕ) := Fin n → Form E

def read (A : Draw E n) (i : ℕ) := if h : i < n then A ⟨i, h⟩ else 0
def next (A : Rows E) : Rows E := fun i => A (i + 1)
def prepend (a : Form E) (A : Rows E) : Rows E := fun i => Nat.casesOn i a A

lemma first_row (n : ℕ) (f : Rows E → ℝ) :
    𝔼 A : Draw E (n + 1), f (read A) =
      𝔼 a, 𝔼 B : Draw E n, f (prepend a (read B)) := by
  let e : Form E × Draw E n ≃ Draw E (n + 1) := Fin.consEquiv (fun _ : Fin (n + 1) => Form E)
  rw [← Fintype.expect_equiv e (fun p => f (prepend p.1 (read p.2))) _ ?_,
    ← Finset.univ_product_univ, Finset.expect_product]
  rintro ⟨a, B⟩
  congr 1
  funext i
  cases i with
  | zero => simp [prepend, e, read]
  | succ i =>
    by_cases hi : i < n
    · change read B i = read (Fin.cons (α := fun _ => Form E) a B) (i + 1)
      rw [read, read, dite_eq_left hi, dite_eq_left (Nat.succ_lt_succ hi)]
      exact (Fin.cons_succ (α := fun _ => Form E) a B ⟨i, hi⟩).symm
    · simp [read, prepend, hi]

def dyad (d : ℕ) : ℝ := 1 / 2 ^ d

lemma dyad_pos (d : ℕ) : 0 < dyad d := by unfold dyad; positivity
lemma dyad_le (d : ℕ) : dyad d ≤ 1 :=
  (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
lemma dyad_succ (d : ℕ) : dyad (d + 1) = dyad d / 2 := by
  rw [dyad, dyad, pow_succ, div_mul_eq_div_div]

def product (j : ℕ) : ℕ → ℝ
  | 0 => 1 - dyad j
  | r + 1 => (1 - dyad (j + r + 1)) * product j r

lemma product_nonneg (j r : ℕ) : 0 ≤ product j r := by
  induction r with
  | zero => exact sub_nonneg.mpr (dyad_le _)
  | succ r ih => exact mul_nonneg (sub_nonneg.mpr (dyad_le _)) ih

lemma product_le (j r : ℕ) : product j r ≤ 1 := by
  induction r with
  | zero => exact sub_le_self _ (dyad_pos _).le
  | succ r ih =>
    exact (mul_le_of_le_one_left (product_nonneg _ _) (sub_le_self _ (dyad_pos _).le)).trans ih

lemma product_lower (j r : ℕ) : 1 - 2 * dyad j + dyad (j + r) ≤ product j r := by
  induction r with
  | zero => simp only [product, Nat.add_zero]; linarith
  | succ r ih =>
    have q := mul_le_mul_of_nonneg_left (product_le j r) (dyad_pos (j + r)).le
    rw [← Nat.add_assoc j r 1, product, dyad_succ]
    linarith

/-! ## The two neighboring ranks of a binary word

Below the word, the flags have the same lower space and their upper
spaces span the space of the word. Above it, they share an upper space
and each lower space contains the space of the word. Both relations
survive a cut by a linear form that hits the required subspaces.
-/

variable {β : Type} {G : Model β} {L : β → Flag E} {s m : Finset β} {d : ℕ}

structure Below (C X Y : Flag E) : Prop where
  equal : X.1 = Y.1
  span : X.2 ⊔ Y.2 = C.1
  left : X.1 ≤ X.2
  right : Y.1 ≤ Y.2

variable {C X Y : Flag E}

omit [Finite E] in
lemma Below.cut {a : Form E} (h : Below C X Y) (hx : hit a X.1) :
    Below (Active.cut a C) (Active.cut a X) (Active.cut a Y) := by
  refine ⟨congrArg (· ⊓ a.ker) h.equal, ?_, inf_le_inf_right _ h.left, inf_le_inf_right _ h.right⟩
  change (X.2 ⊓ a.ker) ⊔ (Y.2 ⊓ a.ker) = C.1 ⊓ a.ker
  rw [← h.span]
  refine le_antisymm (sup_le (inf_le_inf_right _ le_sup_left)
    (inf_le_inf_right _ le_sup_right)) ?_
  obtain ⟨z, hz, ez⟩ := hit_iff.mp hx
  intro v hv
  obtain ⟨hs, hk⟩ := Submodule.mem_inf.mp hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hs
  have e : a x + a y = 0 := by rw [← map_add]; exact hk
  have same : a x = a y := add_right_cancel (e.trans (double _).symm)
  apply Submodule.mem_sup.mpr
  rcases (show ∀ t : F, t = 0 ∨ t = 1 by decide) (a y) with p | p
  · exact ⟨x, Submodule.mem_inf.mpr ⟨hx, same.trans p⟩, y, Submodule.mem_inf.mpr ⟨hy, p⟩, rfl⟩
  · have hz' : z ∈ Y.1 := h.equal ▸ hz
    refine ⟨x + z, Submodule.mem_inf.mpr ⟨X.2.add_mem hx (h.left hz), ?_⟩,
      y + z, Submodule.mem_inf.mpr ⟨Y.2.add_mem hy (h.right hz'), ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, map_add, same, p, ez]; exact double _
    · rw [LinearMap.mem_ker, map_add, p, ez]; exact double _
    · rw [add_add_add_comm, double, add_zero]

structure Above (d : ℕ) (G : Model β) (L : β → Flag E) (s m : Finset β) : Prop where
  flags : System (d + 1) G L s
  dis : ∀ ⦃i⦄, i ∈ s → i ∈ m → False
  dim : ∀ ⦃i⦄, i ∈ m → Module.finrank F (L i).1 = d
  pair : ∀ ⦃i j k⦄, i ∈ m → j ∈ s ∪ m → k ∈ s ∪ m → Around G i j k →
    (i = j ∧ j = k) ∨ (j ∈ s ∧ k ∈ s ∧ (L i).1 ≤ (L j).1 ∧
      (L i).1 ≤ (L k).1 ∧ (L j).2 = (L k).2)

lemma Above.cut (h : Above (d + 1) G L s m) (a : Form E) :
    Above d G (fun i => Active.cut a (L i)) (keep L s (front a)) (keep L m (front a)) := by
  refine ⟨h.flags.after_cut a (subset _ _ _) (fun _ hi => (kept.mp hi).2),
    fun _ hi hj => h.dis (kept.mp hi).1 (kept.mp hj).1,
    fun _ hi => rank_cut (kept.mp hi).2 (h.dim (kept.mp hi).1), ?_⟩
  have mem {i} (hi : i ∈ keep L s (front a) ∪ keep L m (front a)) :
      i ∈ s ∪ m ∧ hit a (L i).1 := by
    simp only [Finset.mem_union, kept, front] at hi ⊢
    exact hi.elim (fun p => ⟨.inl p.1, p.2⟩) (fun p => ⟨.inr p.1, p.2⟩)
  intro i j k hi hj hk e
  obtain ⟨hj, aj⟩ := mem hj
  obtain ⟨hk, ak⟩ := mem hk
  exact (h.pair (kept.mp hi).1 hj hk e).imp_right fun ⟨j', k', p, q, f⟩ =>
    ⟨kept.mpr ⟨j', aj⟩, kept.mpr ⟨k', ak⟩, inf_le_inf_right _ p, inf_le_inf_right _ q,
      congrArg (· ⊓ a.ker) f⟩

end Shannon.Layer.Active.Chain

/-!
## Separating hits from misses

When the binary space was hit, every incident pair belongs to the
successful part. At the one row where the binary space was missed a
pair can instead lie in the missed part. Using that part as the doubled
letter of the ordered gate then preserves all readings.
-/

namespace Shannon.Layer.Active.Chain
open Tensor Target Flags Axial
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {β : Type} {G : Model β}
  {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ} {V : Global cap} {d : ℕ}

structure Link (L : β → Flag E) (i j k : β) : Prop where
  sub : (L i).1 ≤ (L j).1
  eq : (L j).2 = (L k).2

structure Linked (d : ℕ) (G : Model β) (L : β → Flag E) (s m : Finset β) : Prop where
  flags : System d G L s
  dis : ∀ ⦃i⦄, i ∈ s → i ∈ m → False
  pair : ∀ ⦃i j k⦄, i ∈ m → j ∈ s ∪ m → k ∈ s ∪ m → Around G i j k →
    (i = j ∧ j = k) ∨ (j ∈ s ∧ k ∈ s ∧ Link L i j k)

lemma Above.links (h : Above d G L s m) : Linked (d + 1) G L s m :=
  ⟨h.flags, h.dis, fun _ _ _ hi hj hk e => (h.pair hi hj hk e).imp_right
    fun ⟨x, y, p, _, q⟩ => ⟨x, y, p, q⟩⟩

lemma links (h : Marked d G L s m) : Linked d G L s m :=
  ⟨h.flags, h.dis, fun _ _ _ hi hj hk e => (h.pair hi hj hk e).imp_right
    fun ⟨x, y, p, q⟩ => ⟨x, y, p.le, congrArg Prod.snd q⟩⟩

private lemma no_cross (h : System d G L s)
    {a : Form E} {i j k : β} (e : G.H i j k)
    (hi : i ∈ keep L s (missed a)) (hj : j ∈ keep L s (front a))
    (hk : k ∈ keep L s (front a) ∨ k ∈ keep L s (missed a)) : False := by
  have dis := Finset.disjoint_left.mp (h.disjoint a)
  exact (h.separate e (.inr hi) (.inl hj) hk).elim (fun p => dis p.1 hi)
    (fun p => dis hj p.2.1)

lemma Linked.attach (h : Linked d G L s m) (g : Symm G) {a : Form E}
    (ht : t ⊆ keep L s (front a)) (hu : u ⊆ m) :
    Attached G L (keep L s (missed a)) (t ∪ u) := by
  let Y := keep L s (missed a)
  have ds {i} (p : i ∈ Y) (q : i ∈ m) := h.dis (kept.mp p).1 q
  have sub : Y ∪ (t ∪ u) ⊆ s ∪ m :=
    Finset.union_subset ((subset _ _ _).trans Finset.subset_union_left)
      (Finset.union_subset_union (ht.trans (subset _ _ _)) hu)
  have link {i j k} (p : i ∈ Y) (q : j ∈ u) (r : k ∈ Y ∪ (t ∪ u)) (e : G.H i j k) :
      k ∈ Y ∧ (L i).2 = (L k).2 := by
    rcases h.pair (hu q) (Finset.mem_union_left _ (kept.mp p).1) (sub r) (.inl (g.swap e)) with
      ⟨rfl, rfl⟩ | ⟨_, sk, l⟩
    · exact (ds p (hu q)).elim
    exact ⟨kept.mpr ⟨sk, by unfold missed; rw [← l.eq]; exact (kept.mp p).2⟩, l.eq⟩
  have di {i} (p : i ∈ Y) (q : i ∈ t) :=
    no_cross h.flags (G.diag i) p (ht q) (.inl (ht q))
  refine ⟨Finset.disjoint_left.mpr (fun i hi hj =>
    (Finset.mem_union.mp hj).elim (di hi) (fun q => ds hi (hu q))), ?_⟩
  intro i j k hi hj hk e
  rcases Finset.mem_union.mp hj with q | q
  swap
  · exact link hi q hk e
  exfalso
  rcases Finset.mem_union.mp hk with r | r
  · exact no_cross h.flags e hi (ht q) (.inr r)
  rcases Finset.mem_union.mp r with r | r
  · exact no_cross h.flags e hi (ht q) (.inl (ht r))
  exact di (link hi r (Finset.mem_union_right _ hj) (g.swap (g.rot (g.rot e)))).1 q

def Flat (E : Type) [AddCommGroup E] [Module F E] [Finite E]
    (k : ℕ) (V : Global cap) (d : ℕ) (u : ℝ) : Prop :=
  ∀ ⦃β : Type⦄ ⦃G : Model β⦄ ⦃L : β → Flag E⦄ ⦃s : Finset β⦄ ⦃w : β → ℝ⦄,
    System d G L s → Scope (some k) G L s → (∀ i, 0 ≤ w i) →
    u * (∑ i ∈ s, w i) ≤ cost V G w s

variable {k : ℕ} {D : ℝ}

/-- A cut lowers the rank on hits. Retry on flags whose upper space it
misses. This also works before a random test monotone in the upper space. -/
lemma lift_test {α : Type} [Fintype α] [Nonempty α] (P : α → Flag E → Prop)
    (mono : ∀ ⦃b X Y⦄, P b X → X.2 ≤ Y.2 → P b Y)
    (base : ∀ ⦃L : β → Flag E⦄ ⦃s⦄, System d G L s → Scope (some k) G L s →
      D / den d * (∑ i ∈ s, w i) ≤ 𝔼 b, cost V G w (keep L s (P b)))
    (f : System (d + 1) G L s) (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i) :
    D / den (d + 1) * (∑ i ∈ s, w i) ≤ 𝔼 b, cost V G w (keep L s (P b)) := by
  have g := (p k rfl).1
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [keep] using cost_nonneg V G w ∅
  obtain ⟨a, dy, ha⟩ := f.row hs w D
  have dx := subset L s (front a)
  have hit' : ∀ ⦃i⦄, i ∈ keep L s (front a) → hit a (L i).1 := fun _ hi => (kept.mp hi).2
  have x := base (f.after_cut a dx hit') (p.front f a dx hit')
  have y := ih _ dy (f.sub dy.1) (p.sub dy.1)
  refine ha.trans ((add_le_add x y).trans ?_)
  rw [← Finset.expect_add_distrib]
  refine mean_le fun b => sum_cost V hw ?_ ?_ g ?_ ?_
  · intro i hi
    exact kept.mpr ⟨dx (kept.mp hi).1, mono (kept.mp hi).2 inf_le_left⟩
  · intro i hi
    exact kept.mpr ⟨dy.1 (kept.mp hi).1, (kept.mp hi).2⟩
  · intro i j k hi hj hk e
    exact no_cross f (g.rot (g.rot e)) (kept.mp hk).1 (kept.mp hi).1 (.inl (kept.mp hj).1)
  · intro i j k hi hj hk e
    exact no_cross f (g.rot e) (kept.mp hj).1 (kept.mp hk).1 (.inr (kept.mp hi).1)

lemma Flat.lift (h : Flat E k V d (D / den d)) : Flat E k V (d + 1) (D / den (d + 1)) := by
  intro β G L s w f p hw
  have base {M : β → Flag E} {t} (r : System d G M t) (q : Scope (some k) G M t) :
      D / den d * (∑ i ∈ t, w i) ≤ 𝔼 _ : Unit, cost V G w (keep M t fun _ => True) := by
    simpa [keep] using h r q hw
  simpa [keep] using lift_test (fun (_ : Unit) _ => True)
    (fun _ _ _ _ _ => trivial) (V := V) (D := D) (w := w) (@base) f p hw

lemma Linked.split (V : Global cap) (h : Linked d G L s m) (p : Scope (some k) G L s)
    (g : Symm G) (hw : ∀ i, 0 ≤ w i)
    {a : Form E} (ht : t ⊆ keep L s (front a)) (hu : u ⊆ m) {b : ℝ}
    (allow : b = (slope V / 2) / den d ∨ (Flat E k V d b ∧ ∀ ⦃i⦄, i ∈ u → hit a (L i).1)) :
    cost V G w (t ∪ u) + b * (∑ i ∈ keep L s (missed a), w i) ≤
      cost V G w (keep L s (missed a) ∪ (t ∪ u)) := by
  have f := h.flags.sub (subset L s (missed a))
  have sub := p.sub (subset L s (missed a))
  have p := h.attach g ht hu
  rcases allow with rfl | ⟨val, r⟩
  · exact p.charge V g hw f
  refine (add_le_add le_rfl (val f sub hw)).trans
    (sum_cost V hw Finset.subset_union_right Finset.subset_union_left g ?_ ?_)
  · intro i j k hi hj hk e
    have b := p.pair hk hi (Finset.mem_union_right _ hj) (g.rot (g.rot e))
    exact Finset.disjoint_left.mp p.dis b.1 hj
  · intro i j k hi hj hk e
    rcases Finset.mem_union.mp hk with x | x
    · exact no_cross h.flags (g.rot e) hj (ht x) (.inr hi)
    rcases h.pair (hu x) (Finset.mem_union_left _ (kept.mp hi).1)
      (Finset.mem_union_left _ (kept.mp hj).1) (.inl (g.rot (g.rot e))) with ⟨rfl, rfl⟩ | ⟨si, _, l⟩
    · exact h.dis (kept.mp hi).1 (hu x)
    exact (kept.mp hi).2 ((r x).mono (l.sub.trans (h.flags.dims si).1))

/-! ## The reserve for a sequence of cuts

For an ordinary flag of lower dimension d, a random form hits the
lower space with probability 1 − 2⁻ᵈ and misses the upper space with
probability 2⁻⁽ᵈ⁺¹⁾. The normalization in `reserve` makes the expected
price unchanged when the lower dimension drops by one.
-/

/-- The cost left after subtracting the contribution of the marked words. -/
def net {β : Type} (V : Global cap) (d : ℕ) (G : Model β) (w : β → ℝ) (s m : Finset β) :=
  cost V G w (s ∪ m) - markRate V d * ∑ i ∈ m, w i

/-- A hit on the lower space gives c. A miss on the upper space gives u₀. -/
def evolve (d : ℕ) (c u₀ : ℝ) :=
  (1 - dyad d) * c + dyad (d + 1) * u₀

def reserve (D : ℝ) (d : ℕ) := D / (1 - dyad (d + 1))

lemma divisor (d : ℕ) : 0 < 1 - dyad (d + 1) := den_pos d

lemma reserve_zero (j : ℕ) (g : ℝ) : reserve ((1 - dyad (j + 1)) * g) j = g := by
  rw [reserve, mul_comm, mul_div_cancel_right₀ _ (divisor _).ne']

end Shannon.Layer.Active.Chain
