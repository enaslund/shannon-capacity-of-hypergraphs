module

public import Z4ThreeTerm.Quotient
public import Z4ThreeTerm.Masks
import all Init.Data.Nat.Power2.Basic

/-!
# Linear maps, affine bases and high bits

Binary vectors are natural numbers with a dimension bound. We construct
ordered classes by lifting affine flags, Hamming balls and code letters
through binary linear maps.
-/

@[expose] public section

namespace Z4ThreeTerm.Rec
open Finset

/-! ## Binary linear maps and affine bases -/

theorem linear_lt {L : List ℕ} {k : ℕ} (h : ∀ a ∈ L, a < 2 ^ k) (u : ℕ) :
    linear L u < 2 ^ k := by
  induction L generalizing u with
  | nil => simp [linear]
  | cons a L ih =>
    rw [linear]
    apply Nat.xor_lt_two_pow
    · split
      · exact h a (by simp)
      · positivity
    · exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) _

def axis : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 ^ k

theorem axis_lt {i b : ℕ} (h : i ≤ b) : axis i < 2 ^ b := by
  cases i
  · simp [axis]
  · exact Nat.pow_lt_pow_right (by decide) h

theorem axis_inj : Function.Injective axis := by
  intro i j e
  cases i <;> cases j <;> simp only [axis, Nat.succ.injEq] at e ⊢
  · exact False.elim ((ne_of_gt (by positivity)) e.symm)
  · exact False.elim ((ne_of_gt (by positivity)) e)
  · exact (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)).injective e

def Basis (b : ℕ) : Board := ⟨b, fun x => ∃ i ≤ b, x = axis i⟩
def Cross (b : ℕ) := Grid (Basis b) (Basis b)

theorem basis_zero (b : ℕ) : (Basis b).valid (0, 0) :=
  ⟨by simp [Basis], by simp [Basis], 0, Nat.zero_le _, rfl⟩

theorem cross_zero (b : ℕ) : (Cross b).valid (0, 0) := by
  simpa [Cross, combine] using (valid_combine (basis_zero b) (basis_zero b)).1

theorem linear_unit (L : List ℕ) (j : ℕ) :
    linear L (2 ^ j) = L[j]?.getD 0 := by
  induction L generalizing j with
  | nil => simp [linear]
  | cons a L ih =>
    cases j with
    | zero => simp [linear]
    | succ j =>
      rw [linear, Nat.testBit_two_pow]
      simp [Nat.shiftRight_eq_div_pow, pow_succ, ih]

theorem linear_ofFn {b : ℕ} (t : Fin b → ℕ) {i : ℕ} (hi : i < b) :
    linear (List.ofFn t) (2 ^ i) = t ⟨i, hi⟩ := by
  rw [linear_unit, List.getElem?_eq_getElem (by simpa using hi), List.getElem_ofFn]
  rfl

theorem by_axes {f g : ℕ → ℕ} {b : ℕ}
    (fl : ∀ u v, f (u ^^^ v) = f u ^^^ f v)
    (gl : ∀ u v, g (u ^^^ v) = g u ^^^ g v)
    (he : ∀ i < b, f (2 ^ i) = g (2 ^ i)) (u : ℕ) (hu : u < 2 ^ b) : f u = g u := by
  induction b generalizing u with
  | zero =>
    have : u = 0 := by simpa using hu
    subst u
    have h := fl 0 0
    have h' := gl 0 0
    simp at h h'
    exact h.trans h'.symm
  | succ b ih =>
    have lo : f (u % 2 ^ b) = g (u % 2 ^ b) :=
      ih (fun i hi => he i (by omega)) _ (Nat.mod_lt _ (by positivity))
    by_cases h : u < 2 ^ b
    · rwa [Nat.mod_eq_of_lt h] at lo
    have e : u % 2 ^ b ^^^ 2 ^ b = u := by
      refine small_eq (Nat.xor_lt_two_pow (lt_trans (Nat.mod_lt _ (by positivity))
        (Nat.pow_lt_pow_right (by decide) (by omega : b < b + 1)))
        (Nat.pow_lt_pow_right (by decide) (by omega))) hu ?_
      intro i
      rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
      by_cases a : i.val < b
      · simp [a, a.ne']
      have t : i.val = b := by omega
      simp [t, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (le_of_not_gt h) hu]
    rw [← e, fl, gl, lo, he b (by omega)]

theorem inv_linear (L R : List ℕ) {b : ℕ}
    (e : ∀ i < b, linear R (linear L (2 ^ i)) = 2 ^ i)
    {u : ℕ} (hu : u < 2 ^ b) : linear R (linear L u) = u :=
  by_axes (f := fun a => linear R (linear L a)) (g := id)
    (by intros; simp only [linear_xor]) (by intros; rfl) e u hu

/-! ## High symbols of small diameter -/

def support (k x : ℕ) := univ.filter fun i : Fin k => x.testBit i.val

theorem support_inj (k : ℕ) : Function.Bijective (fun x : Fin (2 ^ k) => support k x) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun x y h => Fin.ext (small_eq x.isLt y.isLt fun i => ?_), by simp⟩
  dsimp only at h
  have e := (show i ∈ support k x ↔ i ∈ support k y by rw [h])
  simp [support] at e
  exact e

theorem support_xor (k x y : ℕ) :
    (support k (x ^^^ y)).card ≤ (support k x).card + (support k y).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro i
  simp only [mem_union, support, mem_filter, mem_univ, true_and, Nat.testBit_xor]
  cases x.testBit i.val <;> cases y.testBit i.val <;> decide

/-- Missing at most one of the k bit positions. -/
def far (k x : ℕ) : Bool :=
  let z := (2 ^ k - 1) ^^^ x
  z &&& (z - 1) == 0

theorem far_size {k x : ℕ} (h : far k x) : k ≤ (support k x).card + 1 := by
  let z := (2 ^ k - 1) ^^^ x
  have hh : z &&& (z - 1) = 0 := eq_of_beq h
  have hz : (support k z).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    simp [support] at hi hj
    by_cases e : z = 0
    · simp [e] at hi
    obtain ⟨t, ht⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo e).mp hh
    rw [ht, Nat.testBit_two_pow, decide_eq_true_eq] at hi hj
    exact Fin.ext (hi.symm.trans hj)
  have m : support k (z ^^^ x) = univ := by
    ext i
    simp [support, z, Nat.xor_assoc]
  have h1 := support_xor k z x
  rw [m, card_univ, Fintype.card_fin] at h1
  omega

/-- Half of the cube, excluding its middle layer, restricted to low weight. -/
abbrev Ball (k : ℕ) := (i : Fin (k / 2)) × ↥(powersetCard i.val (univ : Finset (Fin k)))

def vol (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => vol k r + k.factorial / (r.factorial * (k - r).factorial)

theorem vol_eq {k m : ℕ} (h : m ≤ k) :
    (∑ i : Fin m, k.choose i.val) = vol k m := by
  induction m with
  | zero => simp [vol]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih (by omega), vol,
      Nat.choose_eq_factorial_div_factorial (show m ≤ k by omega)]

theorem card_ball (k : ℕ) : Fintype.card (Ball k) = vol k (k / 2) := by
  simpa [Ball, Fintype.card_sigma, card_powersetCard] using vol_eq (k := k) (m := k / 2) (by omega)

noncomputable def withSupport (k : ℕ) :=
  (Equiv.ofBijective (fun x : Fin (2 ^ k) => support k x) (support_inj k)).symm

noncomputable def ballValue {k : ℕ} (x : Ball k) := withSupport k x.2.val

theorem ball_support {k : ℕ} (x : Ball k) : support k (ballValue x) = x.2.val :=
  (withSupport k).symm_apply_apply _

theorem ball_small {k : ℕ} (x : Ball k) : (support k (ballValue x)).card < k / 2 := by
  rw [ball_support, (mem_powersetCard.mp x.2.property).2]
  exact x.1.isLt

theorem ball_inj {k : ℕ} : Function.Injective (ballValue (k := k)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  have h : a.val = b.val := (withSupport k).injective he
  have e : i = j := Fin.ext ((mem_powersetCard.mp a.property).2.symm.trans
    (h ▸ (mem_powersetCard.mp b.property).2))
  subst j
  rw [show a = b from Subtype.ext h]

theorem ball_near {k : ℕ} (x y : Ball k) :
    ¬far k ((ballValue x).val ^^^ (ballValue y).val) := by
  intro h
  have h1 := far_size h
  have h2 := support_xor k (ballValue x) (ballValue y)
  have h3 := ball_small x
  have h4 := ball_small y
  omega

/-! ## Single-symbol alphabets and incidence flags -/

section
variable {A : Board} {tag : ℕ → ℕ} {k : Kind} {i : ℕ}

theorem singleOffer {X : Type} [Fintype X] (f : X → ℕ → Letter)
    (inside : ∀ x a, a < k.count → A.valid (f x a) ∧ tag (f x a).1 = i)
    (step : ∀ x z a b y, a < k.count → b < k.count → A.valid y → tag y.1 ≤ i →
      Hits (f x a) y (f z b) → (a = b → x = z ∧ tag y.1 = i) ∧ ¬ good k a b) :
    Offers A tag k i (Fintype.card X : ℝ) := by
  refine ⟨1, le_rfl, fun n => ?_⟩
  let T : Tile A tag k i n :=
    { Key := Fin n → X
      sym x j a := f (x j) a
      inside x j a := inside _ _
      move := by
        intro x z j a b y ha hb hy he
        by_cases h : tag y.1 ≤ i
        · obtain ⟨h1, h2⟩ := step _ _ _ _ _ ha hb hy h he
          exact ⟨fun e => (h1 e).2.symm.le, fun e => (h2 e).elim⟩
        · omega
      free := by
        intro x y z d e hd he h
        exact funext fun j => ((step _ _ _ _ _ (hd j) (hd j) (inside _ _ (he j)).1
          (inside (y j) _ (he j)).2.le (h j)).1 rfl).1 }
  refine ⟨T, ?_⟩
  change _ ≤ _ * (Fintype.card (Fin n → X) : ℝ)
  simp

theorem common {X : Type} [Fintype X] (f : X → ℕ) {m n : ℕ}
    (hf : ∀ a, f a < m) (hm : 0 < m)
    (hn : m * n ≤ Fintype.card X) :
    ∃ s : Finset X, (∀ a ∈ s, ∀ b ∈ s, f a = f b) ∧ n ≤ s.card := by
  have ht : ∀ a ∈ (univ : Finset X), f a ∈ range m :=
    fun a _ => mem_range.mpr (hf a)
  have hb : (range m).card * n ≤ (univ : Finset X).card := by simpa using hn
  obtain ⟨j, _, hj⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to ht
    (nonempty_range_iff.mpr hm.ne') hb
  refine ⟨_, ?_, hj⟩
  intro a ha b hb'
  exact (mem_filter.mp ha).2.trans (mem_filter.mp hb').2.symm

/-- Each parity has a linear flag separating it from every other possible
middle parity. Use a large fiber of each flag as its high alphabet. -/
theorem flagOffer {X : Type} [Fintype X] (p : X → ℕ)
    (f : X → ℕ → ℕ) (m n : ℕ) (hm : 0 < m) (hn : m * n ≤ 2 ^ A.dim)
    (hf : ∀ x a, f x a < m)
    (hl : ∀ x a b, f x (a ^^^ b) = f x a ^^^ f x b)
    (hp : Function.Injective p)
    (hi : ∀ x, A.valid (p x, 0) ∧ tag (p x) = i)
    (hc : ∀ x y, A.allow y → tag y ≤ i → f x (p x) = f x y → p x = y) :
    Offers A tag .off i ((Fintype.card X : ℝ) * n) := by
  classical
  choose s he hs using fun x => common (fun a : Fin (2 ^ A.dim) => f x a)
    (fun a => hf _ _) hm (show m * n ≤ Fintype.card _ by simpa)
  let I := (x : X) × ↥(s x)
  let c (w : I) := (p w.1, w.2.val.val)
  have h : Offers A tag .off i (Fintype.card I : ℝ) := by
    apply singleOffer (fun w _ => c w)
    · intro w a _
      exact ⟨⟨(hi w.1).1.1, w.2.val.isLt, (hi w.1).1.2.2⟩, (hi w.1).2⟩
    · rintro ⟨x, a⟩ ⟨z, b⟩ u v y _ _ hy htag h
      have e : x = z := hp h.1
      subst z
      have eq : y.1 = p x ^^^ a.val.val ^^^ b.val.val := h.2
      have h1 : f x (p x) = f x y.1 := by
        rw [eq, hl, hl, he x a a.property b b.property, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have h2 := hc x y.1 hy.2.2 htag h1
      have h3 : a.val.val = b.val.val := by
        have hh : (p x ^^^ a.val.val) ^^^ b.val.val = p x := (h2.trans eq).symm
        rw [Nat.xor_assoc] at hh
        have hz : a.val.val ^^^ b.val.val = 0 := cancel (hh.trans (Nat.xor_zero _).symm)
        exact cancel (hz.trans (Nat.xor_self a.val.val).symm) |>.symm
      have ee : a = b := Subtype.ext (Fin.ext h3)
      subst b
      exact ⟨fun _ => ⟨rfl, by rw [← h2, (hi x).2]⟩, by simp [good, marked, Kind.mask]⟩
  apply h.mono (by positivity)
  have h1 : Fintype.card X * n ≤ Fintype.card I := by
    rw [show Fintype.card I = ∑ x, (s x).card by simp [I, Fintype.card_sigma]]
    simpa using sum_le_sum (s := univ) (fun x _ => hs x)
  exact_mod_cast h1

end

/-! ## The elementary basis bound and omitted edges -/

section

/-- Linear functional separating vertex j from all the other vertices,
including when j is the origin. -/
def flag (b j : ℕ) := linear (List.ofFn (fun i : Fin b =>
  if j = 0 ∨ j = i.val + 1 then 1 else 0))

theorem flag_bound (b j p : ℕ) : flag b j p < 2 := by
  apply linear_lt (k := 1)
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  split <;> decide

theorem flag_here {b i j : ℕ} (hi : i ≤ b) :
    flag b j (axis i) = if i = 0 then 0 else if j = 0 ∨ j = i then 1 else 0 := by
  cases i with
  | zero => simp [axis, flag]
  | succ i =>
    rw [axis, flag, linear_ofFn _ (show i < b from hi)]
    simp

theorem flag_eq {b i j : ℕ} (hi : i ≤ b) (hj : j ≤ b)
    (he : flag b i (axis i) = flag b i (axis j)) : i = j := by
  rw [flag_here hi, flag_here hj] at he
  split_ifs at he <;> omega

def baseTag (p : ℕ) := if p = 0 then 0 else 1

theorem baseFirst (b : ℕ) : Offers (Basis b) baseTag .off 0 ((2 : ℝ) ^ b) := by
  have h := flagOffer (A := Basis b) (tag := baseTag) (i := 0) (fun _ : Unit => 0)
    (fun _ _ => 0) 1 (2 ^ b) (by decide) (by simp [Basis]) (by simp) (by simp)
    (by intro x y; simp) (fun _ => ⟨basis_zero b, rfl⟩)
    (by intro x y _ e; unfold baseTag at e; split at e <;> simp_all)
  simpa using h

theorem baseUnits {b : ℕ} (hb : 0 < b) :
    Offers (Basis b) baseTag .off 1 ((b : ℝ) * 2 ^ (b - 1)) := by
  have h := flagOffer (A := Basis b) (tag := baseTag) (i := 1)
    (fun a : Fin b => axis (a.val + 1)) (fun a => flag b (a.val + 1)) 2 (2 ^ (b - 1))
    (by decide)
    (by rw [← pow_succ', Nat.sub_add_cancel hb]; exact le_rfl)
    (fun _ _ => flag_bound _ _ _) (fun _ => linear_xor _)
    (fun a c e => Fin.ext (Nat.succ.inj (axis_inj e)))
    (fun a => ⟨⟨axis_lt a.isLt, by simp [Basis], _, a.isLt, rfl⟩,
      by simp [baseTag, axis]⟩)
    (by rintro x y ⟨j, hj, rfl⟩ _ he; exact congrArg axis (flag_eq x.isLt hj he))
  simpa using h

theorem basis_basic (P : Prices) (a : Aux P) {b : ℕ} {u : ℝ}
    (hb : 0 < b) (hu : 1 ≤ u) (ht : u < 2 ^ b + (b : ℝ) * 2 ^ (b - 1)) :
    Pays (Basis b) u := by
  let v (i : Fin 2) := if i.val = 0 then (2 : ℝ) ^ b else (b : ℝ) * 2 ^ (b - 1)
  apply paySum P a (fun _ : Fin 2 => .off) v (tag := baseTag) (basis_zero b) (by decide)
    (by intro i; dsimp [v]; split <;> positivity) _ hu
  · simpa [Fin.sum_univ_two, v, Prices.value] using ht
  · left; simp [demand]
  · intro i
    refine Fin.cases (baseFirst b) ?_ i
    intro j
    have : j = 0 := Subsingleton.elim _ _
    subst j
    exact baseUnits hb

/-- Parity corresponding to an edge of the complete bipartite graph. -/
def edge (b e : ℕ) := 2 ^ b * axis (e % (b + 1)) + axis (e / (b + 1))

variable {b e : ℕ}

theorem parts (he : e < (b + 1) ^ 2) : e / (b + 1) ≤ b ∧ e % (b + 1) ≤ b :=
  ⟨Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [sq] using he)),
    Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))⟩

theorem edge_low (he : e < (b + 1) ^ 2) : edge b e % 2 ^ b = axis (e / (b + 1)) := by
  simp [edge, Nat.mod_eq_of_lt (axis_lt (parts he).1)]

theorem edge_high (he : e < (b + 1) ^ 2) : edge b e / 2 ^ b = axis (e % (b + 1)) := by
  simp [edge, Nat.mul_add_div (by positivity : 0 < 2 ^ b),
    Nat.div_eq_of_lt (axis_lt (parts he).1)]

theorem edge_inj {i j : ℕ} (hi : i < (b + 1) ^ 2) (hj : j < (b + 1) ^ 2)
    (e : edge b i = edge b j) : i = j := by
  have hl := axis_inj ((edge_low hi).symm.trans ((congrArg (· % 2 ^ b) e).trans (edge_low hj)))
  have hh := axis_inj ((edge_high hi).symm.trans ((congrArg (· / 2 ^ b) e).trans (edge_high hj)))
  have h := Nat.mod_add_div i (b + 1)
  rwa [hl, hh, Nat.mod_add_div, eq_comm] at h

theorem edge_ok (he : e < (b + 1) ^ 2) : (Cross b).valid (edge b e, 0) := by
  have good (j : ℕ) (hj : j ≤ b) : (Basis b).valid (axis j, 0) :=
    ⟨axis_lt hj, by simp [Basis], j, hj, rfl⟩
  simpa only [Cross, combine, Basis, mul_zero, add_zero, edge] using
    (valid_combine (good _ (parts he).1) (good _ (parts he).2)).1

def pairFlag (b e p : ℕ) :=
  flag b (e / (b + 1)) (p % 2 ^ b) ^^^ (flag b (e % (b + 1)) (p / 2 ^ b) <<< 1)

theorem pairFlag_bound (b e p : ℕ) : pairFlag b e p < 4 := by
  unfold pairFlag
  apply Nat.xor_lt_two_pow (n := 2)
  · exact (flag_bound _ _ _).trans (by decide)
  · rw [Nat.shiftLeft_eq]
    have := flag_bound b (e % (b + 1)) (p / 2 ^ b)
    omega

theorem pairFlag_linear (b e x y : ℕ) :
    pairFlag b e (x ^^^ y) = pairFlag b e x ^^^ pairFlag b e y := by
  unfold pairFlag flag
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, linear_xor, linear_xor,
    Nat.shiftLeft_xor_distrib, exchange]

theorem flag_separates (he : e < (b + 1) ^ 2) {p : ℕ} (hp : (Cross b).allow p)
    (h : pairFlag b e (edge b e) = pairFlag b e p) : edge b e = p := by
  obtain ⟨⟨i, hi, ei⟩, ⟨j, hj, ej⟩⟩ := hp
  change p % 2 ^ b = _ at ei
  change p / 2 ^ b = _ at ej
  unfold pairFlag at h
  rw [edge_low he, edge_high he, ei, ej] at h
  have uniq (u v w z : ℕ) (hu : u < 2) (hv : v < 2) (hw : w < 2) (hz : z < 2)
      (e : u ^^^ (v <<< 1) = w ^^^ (z <<< 1)) : u = w ∧ v = z := by
    have : ∀ u v w z : Fin 2, u.val ^^^ (v.val <<< 1) = w.val ^^^ (z.val <<< 1) →
        u = w ∧ v = z := by decide
    have hh := this ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ ⟨z, hz⟩ e
    exact ⟨congrArg Fin.val hh.1, congrArg Fin.val hh.2⟩
  obtain ⟨hl, hh⟩ := uniq _ _ _ _ (flag_bound _ _ _) (flag_bound _ _ _)
    (flag_bound _ _ _) (flag_bound _ _ _) h
  rw [edge, flag_eq (parts he).1 hi hl, flag_eq (parts he).2 hj hh,
    ← ei, ← ej, add_comm, Nat.mod_add_div]

end

/-! ## Projection onto a ball or an auxiliary code -/

variable {A : Board} {tag : ℕ → ℕ} {i k p : ℕ}

theorem cutOffer {K : Kind} (ok : A.valid (p, 0)) (here : tag p = i)
    (only : ∀ y, tag y = i → p = y)
    {π : ℕ → ℕ} (linear : ∀ a b, π (a ^^^ b) = π a ^^^ π b)
    (prior : ∀ y, tag y < i → far k (π (p ^^^ y)))
    {X : Type} [Fintype X] (f : X → ℕ → Fin (2 ^ A.dim))
    (sep : ∀ x z a b, a < K.count → b < K.count →
      (a = b ∨ good K a b) →
      (f x a = f z b → x = z ∧ ¬good K a b) ∧
      ¬far k (π (f x a) ^^^ π (f z b))) :
    Offers A tag K i (Fintype.card X : ℝ) := by
  apply singleOffer (fun x a => (p, (f x a).val))
    (fun x a _ => ⟨⟨ok.1, (f x a).isLt, ok.2.2⟩, here⟩)
  intro x z a b y ha hb _ htag h
  have hy : y.1 = p ^^^ (f x a).val ^^^ (f z b).val := h.2
  have t (hc : a = b ∨ good K a b) : x = z ∧ ¬good K a b ∧ tag y.1 = i := by
    have hs := sep x z a b ha hb hc
    rcases htag.lt_or_eq with lt | eq
    · have hh := prior y.1 lt
      rw [hy, ← Nat.xor_assoc, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, linear] at hh
      exact (hs.2 hh).elim
    · have e := only _ eq
      rw [Nat.xor_assoc] at hy
      have ee : f x a = f z b :=
        Fin.ext (cancel ((cancel (hy.symm.trans (e.symm.trans (Nat.xor_zero _).symm))).trans
          (Nat.xor_self _).symm)).symm
      exact ⟨(hs.1 ee).1, (hs.1 ee).2, eq⟩
  exact ⟨fun he => ⟨(t (.inl he)).1, (t (.inl he)).2.2⟩,
    fun hg => (t (.inr hg)).2.1 hg⟩

theorem ballOffer (ok : A.valid (p, 0)) (here : tag p = i)
    (only : ∀ y, tag y = i → p = y)
    {π : ℕ → ℕ} (linear : ∀ a b, π (a ^^^ b) = π a ^^^ π b)
    (prior : ∀ y, tag y < i → far k (π (p ^^^ y)))
    (bound : ∀ x, π x < 2 ^ k) :
    Offers A tag .off i (↑(2 ^ A.dim * vol k (k / 2) / 2 ^ k : ℕ) : ℝ) := by
  let X := Fin (2 ^ A.dim) × Ball k
  let shift (a : X) := π a.1.val ^^^ (ballValue a.2).val
  have hs (a : X) : shift a < 2 ^ k := Nat.xor_lt_two_pow (bound _) (ballValue a.2).isLt
  have hc : 2 ^ k * (2 ^ A.dim * vol k (k / 2) / 2 ^ k) ≤ Fintype.card X := by
    rw [show Fintype.card X = 2 ^ A.dim * vol k (k / 2) by
      simp only [X, Fintype.card_prod, Fintype.card_fin, card_ball]]
    exact Nat.mul_div_le _ _
  obtain ⟨s, he, hl⟩ := common shift hs (by positivity) hc
  refine Offers.mono (v := (Fintype.card ↥s : ℝ))
    (cutOffer ok here only linear prior (fun x : ↥s => fun _ => x.val.1) ?_)
    (by positivity) (by rw [Fintype.card_coe]; exact_mod_cast hl)
  intro x z a b _ _ _
  have eq := he x x.property z z.property
  dsimp only [shift] at eq
  constructor
  · intro e
    rw [e] at eq
    exact ⟨Subtype.ext (Prod.ext e (ball_inj (Fin.ext (cancel eq)))),
      by simp [good, marked, Kind.mask]⟩
  · have h := congrArg (fun y => y ^^^ (π z.val.1.val ^^^ (ballValue x.val.2).val)) eq
    simp only [exchange (π x.val.1.val) (ballValue x.val.2).val,
      exchange (π z.val.1.val) (ballValue z.val.2).val,
      Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h
    rw [h]
    exact ball_near _ _

def kind : ℕ → Kind
  | 4 => .four
  | 6 => .six
  | 8 => .eight
  | _ => .off

theorem kind_count (k : ℕ) (h : kind k ≠ .off) : (kind k).count = 2 ^ k := by
  unfold kind at *
  split at h <;> first | contradiction | rfl

set_option maxRecDepth 8000 in
theorem good_safe (k : ℕ) (h : kind k ≠ .off) {x : ℕ} (hx : x < 2 ^ k)
    (h1 : marked (kind k) x) : x ≠ 0 ∧ ¬ far k x := by
  have valid : ∀ j ∈ [4, 6, 8], every (fun x => !(marked (kind j) x) ||
      (x != 0 && !far j x)) (2 ^ j) := by decide +kernel
  have hj : k ∈ [4, 6, 8] := by
    unfold kind at h
    split at h <;> first | contradiction | decide
  have he := every_iff.mp (valid k hj) x hx
  simpa [h1] using he

theorem digitOffer (ok : A.valid (p, 0)) (here : tag p = i)
    (only : ∀ y, tag y = i → p = y)
    {π : ℕ → ℕ} (linear : ∀ a b, π (a ^^^ b) = π a ^^^ π b)
    (prior : ∀ y, tag y < i → far k (π (p ^^^ y)))
    (bound : ∀ x, π x < 2 ^ k) (hk : kind k ≠ .off)
    (onto : ∀ x < 2 ^ k, ∃ h : Fin (2 ^ A.dim), π h.val = x) :
    Offers A tag (kind k) i (↑(2 ^ A.dim / 2 ^ k : ℕ) : ℝ) := by
  classical
  choose back hs using onto
  let lift (x : ℕ) : Fin (2 ^ A.dim) := if h : x < 2 ^ k then back x h else
    ⟨0, by positivity⟩
  have right (x : ℕ) (hx : x < (kind k).count) : π (lift x) = x := by
    rw [kind_count _ hk] at hx
    simp [lift, hx, hs]
  obtain ⟨s, he, hl⟩ := common (fun x : Fin (2 ^ A.dim) => π x)
    (fun x => bound _) (by positivity : 0 < 2 ^ k)
    (by simpa only [Fintype.card_fin] using Nat.mul_div_le (2 ^ A.dim) (2 ^ k))
  let f (x : ↥s) (a : ℕ) : Fin (2 ^ A.dim) :=
    ⟨x.val.val ^^^ (lift a).val, Nat.xor_lt_two_pow x.val.isLt (lift a).isLt⟩
  refine Offers.mono (v := (Fintype.card ↥s : ℝ)) (cutOffer ok here only linear prior f ?_)
    (by positivity) (by rw [Fintype.card_coe]; exact_mod_cast hl)
  intro x z a b ha hb hp
  have hv : π (f x a) ^^^ π (f z b) = a ^^^ b := by
    dsimp only [f]
    rw [linear, linear, right a ha, right b hb, he x x.property z z.property, exchange,
      Nat.xor_self, Nat.zero_xor]
  have hs' (e : good (kind k) a b) : a ^^^ b ≠ 0 ∧ ¬far k (a ^^^ b) := by
    rw [kind_count _ hk] at ha hb
    exact good_safe k hk (Nat.xor_lt_two_pow ha hb) e
  rw [hv]
  constructor
  · intro e
    have h : ¬ good (kind k) a b := fun hg => (hs' hg).1 (by rw [← hv, e, Nat.xor_self])
    have ee := hp.resolve_right h
    subst b
    have eq : x.val.val ^^^ (lift a).val = z.val.val ^^^ (lift a).val := congrArg Fin.val e
    rw [Nat.xor_comm, Nat.xor_comm z.val.val] at eq
    exact ⟨Subtype.ext (Fin.ext (cancel eq)), h⟩
  · rcases hp with rfl | hg
    · rw [Nat.xor_self]
      intro ht
      have h := far_size ht
      simp [support] at h
      unfold kind at hk
      split at hk <;> contradiction
    · exact (hs' hg).2

end Z4ThreeTerm.Rec
