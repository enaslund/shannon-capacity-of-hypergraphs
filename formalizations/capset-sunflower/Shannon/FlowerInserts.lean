module

public import Shannon.FlowerProgram

@[expose] public section

/-!
# Inserting restrictions of the binary cube

Selectors 0, 1 and 2 denote the ordinary ordered pair, the six-site
shell and the equal-weight signed triple. Higher selectors choose a
contact and its orientation. Divide all weights by the weight of
the blank, and keep a lower estimate of the reciprocal of the cost.
-/

namespace Shannon.Flower.Wide.Product
open Tensor Target Region Trees Parity

structure Site where
  kind : Kind
  value : Fin 4 → Quote
  refund : Quote

def index (g : Kind) (d : Fin 4) : g.Index := Fin.ofNat g.size (physical g d).val

def site (g : Kind) (v : g.Index → Quote) (r : Quote) : Site :=
  ⟨g, v ∘ index g, r⟩

def regular (b : Book) (c : ℕ) (g : Kind) : Site :=
  let i := c / 2
  let f := g.order (side c)
  let l := f (index g 0)
  site g (fun j => if j = index g 0 then 1 else
    b.atPoint i g (f j) * b.inv (b.slot i g l)) (b.atPoint i g l)

def select (b : Book) : ℕ → Site
  | 0 => site .bin (fun _ => 1) (b.inv 3)
  | 1 => site .shell ![1, Quote.ratio 1 6, Quote.ratio 10 6, Quote.ratio 10 6] (6 * b.inv 0)
  | 2 => site .tri (fun _ => 1) (b.inv 2)
  | c + 3 => regular b c (b.kind (c / 2))

variable {b : Book} (M : Panel b)

def Fits (a : Site) (w : Fin 4 → ℝ) (p : ℝ) :=
  w 0 = 1 ∧ (∀ d, M.L (a.value d) (w d)) ∧ 0 < p ∧ M.L a.refund p⁻¹ ∧
  Costs M.V (⟨relation a.kind, w⟩ : Host (Fin 4)) p

private lemma make {g : Kind} {v : g.Index → Quote} {x : g.Index → ℝ}
    {r : Quote} {p : ℝ} (h : ∀ j, M.L (v j) (x j)) (he : x (index g 0) = 1)
    (hp : 0 < p) (hr : M.L r p⁻¹) (hu : g.model.price M.V x ≤ p) :
    ∃ w p, Fits M (site g v r) w p := by
  obtain ⟨X, hX, t⟩ := ground_cost M.V g.model (fun i => (h i).nonneg)
    ⟨index g 0, he.symm ▸ one_pos⟩
  exact ⟨x ∘ index g, p, he, fun _ => h _, hp, hr,
    (show Costs _ _ p from ⟨X, hX.trans hu, t⟩).map (D := ground g.model x)
      (index g) (fun _ _ _ => id) (fun _ => rfl)⟩

private lemma ordinary :
    ∃ w p, Fits M (select b 0) w p ∧ (∀ d, w d = 1) := by
  have e : (fun _ : Fin 2 => (1 : ℝ)) = ![1, 1] := by funext i; fin_cases i <;> rfl
  have h := ground_cost M.V ordered (w := fun _ => 1) (fun _ => zero_le_one) ⟨0, one_pos⟩
  refine ⟨fun _ => 1, S M.V 1 1, ⟨rfl, fun _ => M.one, one_pos.trans_le M.lowerS,
    M.inverse 3, ?_⟩, fun _ => rfl⟩
  have u := h.map (E := ⟨relation .bin, fun _ => 1⟩) (index .bin)
    (fun _ _ _ => id) (fun _ => rfl)
  rw [e] at u
  exact u

private lemma contact (c : ℕ) (g : Kind) (hg : b.kind (c / 2) = g) :
    ∃ w p, Fits M (regular b c g) w p := by
  let i := c / 2
  let f := g.order (side c)
  let d := index g 0
  let t := M.x i g (f d)
  have ht : 0 < t := M.xp _ _ _
  refine make M (x := fun j => t⁻¹ * M.x i g (f j)) (p := t⁻¹) ?_
    (inv_mul_cancel₀ ht.ne') (inv_pos.mpr ht) ?_ ?_
  · intro j
    split
    next e =>
      subst j
      rw [show t⁻¹ * M.x i g (f d) = 1 from inv_mul_cancel₀ ht.ne']
      exact M.one
    · have e := M.inverse (b.slot i g (f d))
      rw [M.coord_slot i g hg] at e
      rw [mul_comm (t⁻¹)]
      exact (M.point _ _ _).mul e
  · rw [inv_inv]
    exact M.point _ _ _
  · have e := (Kind.contact_order (M.law i g) (side c)).unit
    change g.model.price M.V (fun j => t⁻¹ * (M.x i g ∘ f) j) ≤ t⁻¹
    rw [Model.scale _ _ _ (inv_pos.mpr ht).le, e, mul_one]

/-- The ordinary pair has both weights equal to one. This also
permits the insertion of whole subfamilies on ordinary positions. -/
lemma select_ok (k : ℕ) :
    ∃ w p, Fits M (select b k) w p ∧ (k = 0 → ∀ d, w d = 1) := by
  match k with
  | 0 =>
    obtain ⟨w, p, h, e⟩ := ordinary M
    exact ⟨w, p, h, fun _ => e⟩
  | k + 1 =>
    suffices ∃ w p, Fits M (select b (k + 1)) w p by
      obtain ⟨w, p, h⟩ := this
      exact ⟨w, p, h, fun e => (Nat.succ_ne_zero _ e).elim⟩
    match k with
    | 0 =>
      let u : Fin 4 → ℝ := ![6, 1, 10, 10]
      have hp : 0 < (Mask.P M.V) := one_pos.trans_le (Mask.bounds M.V (b := Mask.odd) (by decide)).1
      refine make M (g := .shell) (x := fun j => (6 : ℝ)⁻¹ * u j) (p := 6⁻¹ * (Mask.P M.V)) ?_
        (inv_mul_cancel₀ (by norm_num : (6 : ℝ) ≠ 0)) (by positivity) ?_ ?_
      · intro j
        change Fin 4 at j
        have h (m : ℕ) : M.L (Quote.ratio m 6) (6⁻¹ * (m : ℝ)) := by
          rw [mul_comm, ← div_eq_mul_inv]
          simpa using Quote.Valid.ratio (x := M.delta) (m := m) (by decide : 0 < 6)
        fin_cases j
        · simpa [u] using M.one
        · simpa [u] using h 1
        · simpa [u] using h 10
        · simpa [u] using h 10
      · rw [mul_inv, inv_inv]
        exact M.six.mul (M.inverse 0)
      · change Cube.shell.price M.V (fun j => 6⁻¹ * u j) ≤ 6⁻¹ * (Mask.P M.V)
        rw [Model.scale _ _ _ (by norm_num : (0 : ℝ) ≤ 6⁻¹)]
        exact mul_le_mul_of_nonneg_left (Mask.p_odd M.V) (by norm_num)
    | 1 =>
      refine make M (x := fun _ => 1) (p := A M.V 1 1 1) (fun _ => M.one)
        rfl (one_pos.trans_le M.lowerU) (M.inverse 2) ?_
      have e : (fun _ : Fin 3 => (1 : ℝ)) = ![1, 1, 1] := by funext i; fin_cases i <;> rfl
      change signed.price M.V (fun _ => 1) ≤ A M.V 1 1 1
      rw [e]
      exact le_rfl
    | c + 2 => exact contact M c _ rfl

end Shannon.Flower.Wide.Product

/-!
## Three restrictions on six overlapping positions

Some layouts use three overlapping restrictions on the six ordinary
positions 3 through 8. A mask in the original restriction maps to the
product of its active letters. Reading in the product then implies the
three pairwise unions of masks are equal.
-/

namespace Shannon.Flower.Wide.Product
open Tensor Region Parity

namespace Insert

def piece : List ℕ → Family
  | [] => .unit
  | k :: l => (piece l).cross (.single k 1)

def indicator (l : List ℕ) : Word := fun i => if i ∈ l then 1 else 0

lemma contains {l : List ℕ} (h : l.Nodup) : (piece l).Has (indicator l) := by
  induction l with
  | nil => exact funext fun i => by simp [indicator]
  | cons k l ih =>
    obtain ⟨hk, hl⟩ := List.nodup_cons.mp h
    refine ⟨_, letter k 1, ih hl, rfl, ?_, ?_⟩
    · intro i
      by_cases e : k = i
      · subst i
        exact .inl (by simp [indicator, hk])
      · exact .inr (by simp [letter, e])
    · funext i
      by_cases e : k = i
      · subst i
        simp [indicator, merge, hk, letter]
      · by_cases hi : i ∈ l <;> simp [indicator, merge, letter, hi, e, Ne.symm e]

def bundle : List ℕ → Family
  | [] => .empty
  | k :: l => Gate.overlay (bundle l) (piece k.bitIndices.reverse)

def encode (x : ℕ) : Word := fun i => if x.testBit i then 1 else 0

lemma member {x : ℕ} {l : List ℕ} (h : x ∈ l) : (bundle l).Has (encode x) := by
  induction l with
  | nil => simp at h
  | cons k l ih =>
    rw [bundle]
    apply Gate.covers
    rcases List.mem_cons.mp h with rfl|e
    · right
      have j : encode x = indicator x.bitIndices.reverse := by
        funext i
        simp [encode, indicator]
      rw [j]
      exact contains (by simp)
    · exact .inl (ih e)

def slice (n : ℕ) (sizes : List ℕ) :=
  (((List.range (2 ^ n)).filter fun i => i.bitIndices.length ∈ sizes).map (· <<< 3)).reverse

def blocks : Bool → List Family
  | false => []
  | true => [bundle (slice 6 [1, 3, 6]), bundle (slice 5 [1, 3]), bundle (slice 4 [2, 4]),
    bundle (slice 6 [2, 4])]

def price (b : Book) (use : Bool) (i : ℕ) : Quote :=
  if use then
    match i with
    | 0 => b.point 0
    | 1 => 5 * b.point 2
    | 2 => b.point 5
    | 3 => b.point 1
    | _ => .idle
  else .idle

def Link (l r : List ℕ) (d : ℕ) : Prop :=
  ∀ x ∈ l, x <<< d ∈ r ∧ x <<< d < 2 ^ 9 ∧ ∀ i ∈ List.range 3, (x <<< d).testBit i = false

instance (l r d) : Decidable (Link l r d) := by unfold Link; infer_instance

variable {q : Shape} {D : Space q} {b : Book} {M : Panel b}

def Ordinary (D : Space q) := ∀ i, 3 ≤ i → i < 9 → q i = .bin ∧ ∀ u, D.mass i u = 1

private lemma binary : ∀ a b c : Bool,
    relation .bin (if a then 1 else 0) (if b then 1 else 0) (if c then 1 else 0) →
    (a || b) = (b || c) ∧ (b || c) = (c || a) := by decide +kernel

lemma pay (e : Ordinary D) {l r : List ℕ} {a : ℝ} {v : Quote} {d : ℕ}
    (p : Mask.Pay M.V Mask.unit l a) (h : Link l r d) (s : M.L v a) :
    Pays M D (bundle r) v := by
  have valid (x) (hx : x ∈ l) (j) (hj : (x <<< d).testBit j = true) :
      3 ≤ j ∧ j < 9 := by
    constructor
    · by_contra! g
      exact Bool.false_ne_true ((h x hx).2.2 j (List.mem_range.mpr g) |>.symm.trans hj)
    · by_contra! g
      have z := (h x hx).2.1.trans_le (Nat.pow_le_pow_right (by decide) g)
      exact Bool.false_ne_true ((Nat.testBit_eq_false_of_lt z).symm.trans hj)
  refine ⟨a, .inr (Has.embed p (fun x => encode (x <<< d))
    (fun x hx => member (h x hx).1) ?_ ?_), s⟩
  · intro x y z hx hy hz u
    have per (i : ℕ) : (x.testBit i || y.testBit i) = (y.testBit i || z.testBit i) ∧
        (y.testBit i || z.testBit i) = (z.testBit i || x.testBit i) := by
      have j (x : ℕ) : (x <<< d).testBit (i + d) = x.testBit i := by
        simp [Nat.testBit_shiftLeft]
      by_cases a : q (i + d) = .bin
      · have m := u (i + d)
        simp only [a, encode, j] at m
        exact binary _ _ _ m
      · have m (w) (hw : w ∈ l) : w.testBit i = false := by
          apply Bool.eq_false_iff.mpr
          intro g
          have t := valid w hw _ ((j w).trans g)
          exact a (e _ t.1 t.2).1
        simp [m x hx, m y hy, m z hz]
    exact ⟨Nat.eq_of_testBit_eq fun i => by simpa only [Nat.testBit_or] using (per i).1,
      Nat.eq_of_testBit_eq fun i => by simpa only [Nat.testBit_or] using (per i).2⟩
  · intro x hx
    change (∏ j ∈ Finset.range D.size, D.mass j (encode (x <<< d) j)) = 1
    apply Finset.prod_eq_one
    intro i _
    unfold encode
    split
    next g =>
      have b := valid x hx i g
      exact (e _ b.1 b.2).2 _
    · exact D.blank _

set_option maxHeartbeats 5000000 in
theorem paid {p : Plan} {D : Space p.shape} {use : Bool} (h : use = true → Ordinary D)
    (hp : p.blocks = blocks use) (i : ℕ) : Pays M D (p.block i) (price b use i) := by
  rw [Plan.block, hp]
  cases use
  · exact Paid.empty
  specialize h rfl
  match i with
  | 0 =>
    refine pay h (d := 3) (Mask.whole M.V (b := Mask.odd) (by decide))
      (by decide +kernel) ?_
    exact M.p
  | 1 =>
    exact pay h (d := 2) (Mask.five_odd M.V) (by decide +kernel) (M.five.mul M.u)
  | 2 =>
    refine pay h (d := 1) (Mask.whole M.V (b := Mask.four) (by decide))
      (by decide +kernel) ?_
    exact M.pairs
  | 3 =>
    refine pay h (d := 3) (Mask.whole M.V (b := Mask.even) (by decide))
      (by decide +kernel) ?_
    exact M.q
  | _ + 4 => exact Paid.empty

end Insert
end Shannon.Flower.Wide.Product
