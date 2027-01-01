module

public import Shannon.TagProduct
public import Shannon.Layer
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The four letters at rank zero

At rank zero we have four letters. Label the returning letter 3.
Up to permutation, the only nonconstant weak triples are 013 and
233. A word containing a single return can be encoded over the
ternary alphabet. Count these words and then take a supporting
line to get a bound uniform in their weight.
-/

noncomputable section
namespace Shannon.Layer.Active.Return.Leaf
open Tensor Target Flags
open scoped Classical BigOperators Fin.CommRing

section
variable {n : ℕ}

/-- The single return is letter 3. Letter 2 is the ordinary type Z.
The proper triples are 013 and 233, in any order. -/
def pattern (a b c : Fin 4) :=
  let l := [a, b, c]
  (a == b && b == c) || (3 ∈ l && ((0 ∈ l && 1 ∈ l) || (2 ∈ l && l.count 3 == 2)))

def alphabet : Model (Fin 4) := ⟨fun i j k => pattern i j k, by decide⟩

abbrev Seq (n : ℕ) := Fin n → Fin 4

def one (x : Seq n) := ∃ j, ∀ i, x i = 3 ↔ i = j
def α : Fin 4 → Fin 3 := ![0, 1, 1, 2]
def β : Fin 4 → Fin 3 := ![0, 0, 1, 0]

def encode (x : Seq n) : Word (Fin n ⊕ Fin n) := Sum.elim (α ∘ x) (β ∘ x)
def charge (x : Seq n) := res (encode x)
def digit (i : Fin 4) := α i + β i

variable {x y z : Seq n}

lemma injective : Function.Injective (encode (n := n)) := by
  intro x y e
  funext i
  exact (show ∀ a b, α a = α b → β a = β b → a = b by decide) _ _
    (congrFun e (Sum.inl i)) (congrFun e (Sum.inr i))

lemma single_of (h : one x) : single (encode x) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨Sum.inl i, ?_⟩
  rintro (j | j)
  · exact (show ∀ a, α a = 2 ↔ a = 3 by decide) _ |>.trans
      ((hi j).trans (by simp))
  · simp only [encode, Sum.elim_inr, Function.comp_apply, reduceCtorEq]
    exact iff_false_intro ((show ∀ a, β a ≠ 2 by decide) _)

lemma charge_eq (x : Seq n) : charge x = res (digit ∘ x) := by
  simp [charge, res, encode, Fintype.sum_sum_type, digit, Finset.sum_add_distrib]

lemma line (h : (Tags.words alphabet n).H x y z) :
    C3 (charge x) (charge y) (charge z) := by
  rw [charge_eq, charge_eq, charge_eq]
  apply residue_line
  exact fun i => (show ∀ a b c, pattern a b c → C3 (digit a) (digit b) (digit c) by
    unfold C3; decide) _ _ _ (h i)

lemma together (hx : one x) (hy : one y) (hz : one z)
    (h : (Tags.words alphabet n).H x y z) (e : charge x = charge y)
    (i : Fin n) (px : x i = 3) (py : y i = 3) : z i = 3 := by
  obtain ⟨ix, ex⟩ := hx
  obtain ⟨iy, ey⟩ := hy
  obtain ⟨j, ez⟩ := hz
  obtain rfl := (ex i).mp px
  obtain rfl := (ey i).mp py
  by_contra f
  have ne : i ≠ j := (ez i).not.mp f
  have v (k : Fin n) (nk : k ≠ j) : digit (x k) = digit (y k) := by
    by_cases ek : k = i
    · rw [ek, px, py]
    exact (show ∀ a b c, pattern a b c → a ≠ 3 → b ≠ 3 → c ≠ 3 → digit a = digit b by
      decide) _ _ _ (h k) ((ex k).not.mpr ek) ((ey k).not.mpr ek) ((ez k).not.mpr nk)
  have dj : digit (x j) ≠ digit (y j) :=
    (show ∀ a b c, pattern a b c → a ≠ 3 → b ≠ 3 → c = 3 → digit a ≠ digit b by
      decide) _ _ _ (h j) ((ex j).not.mpr ne.symm) ((ey j).not.mpr ne.symm) ((ez j).mpr rfl)
  rw [charge_eq, charge_eq] at e
  apply dj
  simpa using res_eq_on {j} e (fun k hk => v k (by simpa using hk))

lemma aligned (hx : one x) (hy : one y) (hz : one z)
    (h : (Tags.words alphabet n).H x y z) (e : charge x = charge y) (f : charge y = charge z) :
    (words _).H (encode x) (encode y) (encode z) := by
  have rot {x y z : Seq n} (h : (Tags.words alphabet n).H x y z) :
      (Tags.words alphabet n).H y z x :=
    fun i => (show ∀ a b c, pattern a b c → pattern b c a by decide) _ _ _ (h i)
  have aux : ∀ a b c, pattern a b c → (a = 3 → b = 3 → c = 3) → (b = 3 → c = 3 → a = 3) →
      (c = 3 → a = 3 → b = 3) → C3 (α a) (α b) (α c) ∧ C3 (β a) (β b) (β c) := by
    unfold C3; decide
  have v (i) := aux _ _ _ (h i) (together hx hy hz h e i) (together hy hz hx (rot h) f i)
    (together hz hx hy (rot (rot h)) (e.trans f).symm i)
  rintro (i | i)
  · exact (v i).1
  · exact (v i).2

end

/-! ## Cost of the words with a single return -/

variable {V : Global cap} {η a b z t : ℝ} {n : ℕ}

private lemma same_charge (hη : 0 ≤ η) (R : RankBound V η)
    (w : Seq n → ℝ) (hw : ∀ x, 0 ≤ w x) (a : Fin 3) :
    let s := (Finset.univ.filter one).filter (fun x : Seq n => charge x = a)
    η * ∑ x ∈ s, w x ≤ cost V (Tags.words alphabet n) w s := by
  intro s
  have elem {x} (h : x ∈ s) : one x ∧ charge x = a := by
    simpa [s] using h
  apply R.residue hη _ w hw s encode injective a
  · exact fun _ hx => ⟨single_of (elem hx).1, (elem hx).2⟩
  intro x hx y hy z hz h
  obtain ⟨px, ex⟩ := elem hx
  obtain ⟨py, ey⟩ := elem hy
  obtain ⟨pz, ez⟩ := elem hz
  exact aligned px py pz h (ex.trans ey.symm) (ey.trans ez.symm)

lemma single_price (hη : 0 ≤ η) (R : RankBound V η)
    (w : Seq n → ℝ) (hw : ∀ x, 0 ≤ w x) :
    capacity C3 / 3 * (η * ∑ x ∈ Finset.univ.filter one, w x) ≤
      (Tags.words alphabet n).price V w := by
  let s := Finset.univ.filter (one (n := n))
  let u a := s.filter fun x => charge x = a
  let v a := η * ∑ x ∈ u a, w x
  have e : ∑ a, v a = η * ∑ x ∈ s, w x := by
    unfold v u
    rw [← Finset.mul_sum, Finset.sum_fiberwise]
  rw [← e, ← cost_univ]
  refine (average V v (fun i => mul_nonneg hη (Finset.sum_nonneg fun x _ => hw x))).trans
    (quotient V _ _ ternary _ u v hw (fun _ => Finset.subset_univ _) ?_ (same_charge hη R w hw))
  intro i j k x y z hx hy hz h
  rw [← (Finset.mem_filter.mp hx).2, ← (Finset.mem_filter.mp hy).2, ← (Finset.mem_filter.mp hz).2]
  exact line h

private lemma restricted (w : Fin 4 → ℝ) (p : Fin n → Fin 4 → Prop) :
    ∑ x ∈ Finset.univ.filter (fun x => ∀ i, p i (x i)), Tags.weight w x =
      ∏ i, ∑ j : Fin 4, if p i j then w j else 0 := by
  simp only [Finset.sum_filter, Fintype.prod_sum, Fintype.prod_ite_zero, Tags.weight]
  congr! 3

lemma single_sum (n : ℕ) (a b z t : ℝ) :
    ∑ x ∈ Finset.univ.filter (one (n := n + 1)), Tags.weight ![a, b, z, t] x =
      (n + 1 : ℕ) * (t * (a + b + z) ^ n) := by
  let D (j : Fin (n + 1)) := Finset.univ.filter (fun x : Seq (n + 1) => ∀ i, x i = 3 ↔ i = j)
  have e : Finset.univ.filter one = Finset.univ.biUnion D := by ext x; simp [one, D]
  have disj : (↑(Finset.univ : Finset (Fin (n + 1))) : Set _).PairwiseDisjoint D := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro x hi hj
    exact hij (((Finset.mem_filter.mp hj).2 i).mp (((Finset.mem_filter.mp hi).2 i).mpr rfl))
  rw [e, Finset.sum_biUnion disj]
  have aux (j : Fin (n + 1)) :
      ∑ x ∈ D j, Tags.weight ![a, b, z, t] x = t * (a + b + z) ^ n := by
    unfold D
    refine Eq.trans ?_ ((restricted ![a, b, z, t] (fun i l => l = 3 ↔ i = j)).trans ?_)
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext x; simp
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    congr 1
    · norm_num [Fin.sum_univ_succ]
    · rw [Finset.prod_congr rfl (g := fun _ => a + b + z) ?_]
      · simp
      intro i hi
      norm_num [Fin.sum_univ_succ, (Finset.mem_erase.mp hi).1]
      ring
  simp [aux]

theorem power (hη : 0 ≤ η) (R : RankBound V η) (n : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    capacity C3 / 3 * (η * ((n + 1 : ℕ) * (t * (a + b + z) ^ n))) ≤
      (alphabet.price V ![a, b, z, t]) ^ (n + 1) := by
  have hw (i) : 0 ≤ ![a, b, z, t] i := by fin_cases i <;> assumption
  rw [← Tags.price_words V alphabet hw, ← single_sum]
  exact single_price hη R _ (Tags.pos hw)

/-! ## A linear price for a returning letter -/

variable {c : ℝ}

def Line (V : Global cap) (c : ℝ) : Prop :=
  ∀ a b z t : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ z → 0 ≤ t →
    a + b + z + c * t ≤ alphabet.price V ![a, b, z, t]

private lemma initial (V : Global cap) (a b z t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z)
    (ht : 0 ≤ t) : a + b + z ≤ alphabet.price V ![a, b, z, t] := by
  have hw (i) : 0 ≤ ![a, b, z, t] i := by fin_cases i <;> assumption
  have h : (independent (Fin 3)).price V ![a, b, z] ≤ alphabet.price V ![a, b, z, t] :=
    Tags.map_price V hw Fin.castSucc (by intro i; fin_cases i <;> exact le_rfl) (by
      intro i j k _ _ _
      exact (show ∀ i j k : Fin 3, pattern i.castSucc j.castSucc k.castSucc → i = j ∧ j = k by
        decide) i j k)
  rw [independent_price _ _ (by intro i; fin_cases i <;> assumption)] at h
  simpa [Fin.sum_univ_succ, add_assoc] using h

theorem slope (hη : 0 ≤ η) (R : RankBound V η) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (h : 2.718282 * c ≤ capacity C3 / 3 * η) : Line V c := by
  intro a b z t ha hb hz ht
  let p := a + b + z
  have hz' : p ≤ alphabet.price V ![a, b, z, t] := initial V a b z t ha hb hz ht
  rcases (show 0 ≤ p by unfold p; positivity).eq_or_lt with hp | hp
  · have low : t ≤ alphabet.price V ![a, b, z, t] := alphabet.lower V ![a, b, z, t] 3
    change p + c * t ≤ _
    rw [← hp, zero_add]
    exact (mul_le_of_le_one_left ht hc').trans low
  rcases (mul_nonneg hc ht).eq_or_lt with e | e
  · rw [← e, add_zero]; exact hz'
  have hcp := pos_of_mul_pos_left e ht
  have htp := pos_of_mul_pos_right e hc
  let n := ⌊p / (c * t)⌋₊
  let m := n + 1
  have hm : 0 < (m : ℝ) := by unfold m; positivity
  let d := p / m / c
  have hd : 0 < d := by unfold d; positivity
  have l : d ≤ t := by
    rw [show d = p / m / c from rfl, div_le_iff₀ hcp, div_le_iff₀ hm,
      mul_comm t, mul_comm _ (m : ℝ)]
    apply (div_le_iff₀ e).mp
    unfold m
    push_cast
    exact le_of_lt (Nat.lt_floor_add_one _)
  have ds : c * d = p / m := mul_div_cancel₀ _ hcp.ne'
  have bound : p + c * d ≤ alphabet.price V ![a, b, z, d] := by
    apply le_of_pow_le_pow_left₀ (show m ≠ 0 by simp [m]) (alphabet.nonneg V _)
    rw [ds, show p + p / m = (1 + (1 : ℝ) / m) * p by ring, mul_pow]
    have exp : (1 + 1 / (m : ℝ)) ^ m ≤ 2.718282 := by
      refine (pow_le_pow_left₀ (by positivity)
        ((add_comm _ _).le.trans (Real.add_one_le_exp _)) m).trans ?_
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm.ne']
      linarith [Real.exp_one_lt_d9]
    refine (mul_le_mul_of_nonneg_right exp (pow_nonneg hp.le m)).trans
      (le_trans ?_ (power hη R n ha hb hz hd.le))
    have aux : (m : ℝ) * d * c = p := by rw [mul_assoc, mul_comm d, ds, mul_div_cancel₀ _ hm.ne']
    have q := mul_le_mul_of_nonneg_left h (show 0 ≤ (m : ℝ) * d * p ^ n by positivity)
    change 2.718282 * p ^ (n + 1) ≤ capacity C3 / 3 * (η * ((m : ℝ) * (d * p ^ n)))
    rw [pow_succ]
    linear_combination q - 2.718282 * p ^ n * aux
  have h₁ := div_pos hd htp
  have h₂ := sub_nonneg.mpr ((div_le_one htp).mpr l)
  have mix : alphabet.price V ![a, b, z, d] ≤ d / t * alphabet.price V ![a, b, z, t] +
      (1 - d / t) * alphabet.price V ![a, b, z, 0] := by
    apply alphabet.mix V _ _ h₁.le h₂
    · intro i; fin_cases i <;> simp [div_mul_cancel₀ _ htp.ne'] <;> linarith
    · intro i; fin_cases i <;> simp [ha, hb, hz, ht]
    · intro i; fin_cases i <;> simp [ha, hb, hz]
  have up : alphabet.price V ![a, b, z, 0] ≤ p := by
    have u := alphabet.upper V (w := ![a, b, z, 0]) (by intro i; fin_cases i <;> simp [ha, hb, hz])
    simpa [Fin.sum_univ_succ, p, add_assoc] using u
  apply le_of_mul_le_mul_left _ h₁
  rw [mul_add (d / t), ← mul_assoc, mul_right_comm (d / t) c, div_mul_cancel₀ _ htp.ne']
  change d / t * p + d * c ≤ _
  linarith only [bound, mix, mul_le_mul_of_nonneg_left up h₂]

end Shannon.Layer.Active.Return.Leaf
