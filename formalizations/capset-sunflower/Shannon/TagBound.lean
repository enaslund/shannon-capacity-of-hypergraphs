module

public import Shannon.TagProduct

@[expose] public section

/-!
# Reading a binary tag on selected letters

For k erased positions, k+1 independent equations suffice with probability
at least a half. The same equations will test all words of the same layer.
-/

noncomputable section
namespace Shannon.Layer.Tags
open Tensor Flags Active
open scoped Classical BigOperators

abbrev Bits (n : ℕ) := Fin n → F
abbrev Map (n k : ℕ) := Bits n →ₗ[F] Bits (k + 1)

variable {n k : ℕ}

private lemma constant (k : ℕ) (x : Bits (k + 1)) :
    𝔼 b, ind (x = b) = 1 / 2 ^ (k + 1) := by
  have eq : ∑ b, ind (x = b) = 1 := by
    rw [Finset.sum_eq_single x]
    · simp [ind]
    · exact fun y _ ne => by simp [ind, Ne.symm ne]
    · simp
  rw [Finset.expect_eq_sum_div_card, eq]
  simp [Bits, ZMod.card]

private lemma collision (k : ℕ) {x : Bits n} (hx : x ≠ 0) :
    𝔼 M : Map n k, ind (M x = 0) = 1 / 2 ^ (k + 1) := by
  have ex : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx
  obtain ⟨i, hi⟩ := ex
  have hi' : x i = 1 := (by decide : ∀ t : F, t ≠ 0 → t = 1) _ hi
  have eq (b : Bits (k + 1)) :
      (𝔼 M : Map n k, ind (M x = 0)) = 𝔼 M : Map n k, ind (M x = b) := by
    let f : Map n k := (LinearMap.proj i : Form (Bits n)).smulRight b
    have a : f x = b := by change (x i) • b = b; rw [hi', one_smul]
    refine Fintype.expect_equiv (Equiv.addRight f) _ _ fun g => ?_
    change ind (g x = 0) = ind (g x + f x = b)
    simp [a]
  rw [← Fintype.expect_const (ι := Bits (k + 1)) (𝔼 M : Map n k, ind (M x = 0))]
  refine (mean_eq eq).trans ?_
  rw [Finset.expect_comm]
  simp_rw [constant, Fintype.expect_const]

private def lift (s : Finset (Fin n)) (u : s → F) : Bits n :=
  fun i => if h : i ∈ s then u ⟨i, h⟩ else 0

def good (s : Finset (Fin n)) (M : Map n k) :=
  ∀ x : Bits n, (∀ i ∉ s, x i = 0) → M x = 0 → x = 0

lemma success (s : Finset (Fin n)) (hs : s.card = k) :
    1 / 2 ≤ 𝔼 M : Map n k, ind (good s M) := by
  let d := (Finset.univ.image (lift s)).erase 0
  have size : (d.card : ℝ) ≤ 2 ^ k := by
    have e := (Finset.card_le_card (Finset.erase_subset 0 (Finset.univ.image (lift s)))).trans
      Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hs, ZMod.card] at e
    exact_mod_cast e
  have fail (M : Map n k) :
      1 - ind (good s M) ≤ ∑ x ∈ d, ind (M x = 0) := by
    by_cases a : good s M
    · simp only [ind, a, ↓reduceIte, sub_self]
      exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
    have na := a
    unfold good at na
    push Not at na
    obtain ⟨x, hx, hx', h⟩ := na
    have hd : x ∈ d := by
      refine Finset.mem_erase.mpr ⟨h, Finset.mem_image.mpr ⟨fun i => x i, Finset.mem_univ _, ?_⟩⟩
      ext i
      by_cases hi : i ∈ s
      · simp [lift, hi]
      simp [lift, hi, hx i hi]
    simpa [ind, a, hx'] using Finset.single_le_sum
      (f := fun y => ind (M y = 0)) (fun _ _ => by unfold ind; split <;> norm_num) hd
  have a := mean_le fail
  rw [Finset.expect_sub_distrib, Fintype.expect_const, Finset.expect_sum_comm] at a
  have eq : (∑ x ∈ d, 𝔼 M : Map n k, ind (M x = 0)) = (d.card : ℝ) * (1 / 2 ^ (k + 1)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun x hx => collision k (Finset.mem_erase.mp hx).1
  rw [eq] at a
  have b := a.trans (mul_le_mul_of_nonneg_right size (by positivity))
  rw [pow_succ] at b
  have h : (2 : ℝ) ^ k * (1 / (2 ^ k * 2)) = 1 / 2 := by field_simp
  linarith

def accept (s : Finset (Fin n)) (x : Bits n) (M : Map n k) (b : Bits (k + 1)) :=
  s.card = k ∧ good s M ∧ M x = b

lemma rate (s : Finset (Fin n)) (x : Bits n) (hs : s.card = k) :
    1 / 4 * (1 / 2) ^ k ≤ 𝔼 M : Map n k, 𝔼 b : Bits (k + 1), ind (accept s x M b) := by
  simp only [accept, hs, true_and, ind_and, ← Finset.mul_expect, constant, ← Finset.expect_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (success s hs)
    (by positivity : (0 : ℝ) ≤ 1 / 2 ^ (k + 1)))
  rw [div_pow, one_pow, pow_succ]; field_simp; norm_num

end Shannon.Layer.Tags

/-!
## Reading a tag only on selected letters

A reading at one position forces equality of the other two tags.
On a power, a common system of equations then recovers those two tags
at every erased position as well.
-/

namespace Shannon.Layer.Tags
open Tensor Target Flags Active
open scoped Classical BigOperators

variable {ι β : Type} {T : Graph} {G : Model ι} {Q : Model β}

/-- One tagged copy per quotient letter. -/
structure Code (G : Model ι) (Q : Model β) where
  letter : β → ι
  tag : β → F
  read : β → Prop
  pair : ∀ i j k, G.H (letter i) (letter j) (letter k) → read i → tag j = tag k
  proj : ∀ i j k, G.H (letter i) (letter j) (letter k) → tag i = tag j → tag j = tag k →
    Q.H i j k

namespace Code

variable (C : Code G Q) (w : ι → ℝ) {n k : ℕ}

def lifted (i : β) := (if C.read i then 1 else 1 / 2 : ℝ) * w (C.letter i)
def erased (u : Fin n → β) := Finset.univ.filter fun i => ¬ C.read (u i)
def kept (M : Map n k) (b : Bits (k + 1)) (u : Fin n → β) :=
  accept (C.erased u) (C.tag ∘ u) M b

lemma agree {M : Map n k} {b : Bits (k + 1)} {u v t : Fin n → β}
    (hu : C.kept M b u) (hv : C.kept M b v) (ht : C.kept M b t)
    (e : ∀ i, G.H (C.letter (u i)) (C.letter (v i)) (C.letter (t i))) :
    C.tag ∘ v = C.tag ∘ t := by
  apply sub_eq_zero.mp
  apply hu.2.1
  · intro i hi
    simp [erased] at hi
    exact sub_eq_zero.mpr (C.pair _ _ _ (e i) hi)
  rw [map_sub, hv.2.2, ht.2.2, sub_self]

def term (M : Map n k) (b : Bits (k + 1)) (u : Fin n → β) :=
  ind (C.kept M b u) * weight w (C.letter ∘ u)

lemma term_pos (hw : ∀ i, 0 ≤ w i) (M : Map n k) (b : Bits (k + 1)) (u : Fin n → β) :
    0 ≤ C.term w M b u := by
  apply mul_nonneg _ (pos hw _)
  unfold ind; split <;> norm_num

def mean (k : ℕ) (u : Fin n → β) := 𝔼 M : Map n k, 𝔼 b, C.term w M b u

lemma mean_pos (hw : ∀ i, 0 ≤ w i) (k : ℕ) (u : Fin n → β) : 0 ≤ C.mean w k u :=
  mean_nonneg _ fun _ => mean_nonneg _ fun _ => C.term_pos w hw _ _ _

lemma lower (hw : ∀ i, 0 ≤ w i) (u : Fin n → β) :
    1 / 4 * weight (C.lifted w) u ≤ ∑ k ∈ Finset.range (n + 1), C.mean w k u := by
  have e : weight (C.lifted w) u =
      (1 / 2) ^ (C.erased u).card * weight w (C.letter ∘ u) := by
    simp only [weight, lifted, Finset.prod_mul_distrib, Function.comp_apply]
    congr 1
    rw [← Finset.prod_const]
    simp only [erased, Finset.prod_filter, ite_not]
  rw [e, ← mul_assoc]
  have hk : (C.erased u).card ∈ Finset.range (n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using (C.erased u).card_le_univ))
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => C.mean w k u)
    (fun _ _ => C.mean_pos w hw _ _) hk)
  simp only [mean, term, kept, ← Finset.expect_mul]
  exact mul_le_mul_of_nonneg_right (rate _ _ rfl) (pos hw _)

variable [Fintype ι] [Fintype β] (V : Global T)

lemma upper (hw : ∀ i, 0 ≤ w i) (g : Symm G) (M : Map n k) (b : Bits (k + 1)) :
    (words Q n).price V (C.term w M b) ≤ (G.price V w) ^ n := by
  rw [← price_words V G hw]
  refine map_price V (pos hw) (fun u => C.letter ∘ u) ?_ ?_
  · intro i
    apply mul_le_of_le_one_left (pos hw _)
    unfold ind; split <;> norm_num
  intro i j l hi hj hl e
  have a (u : Fin n → β) (hu : 0 < C.term w M b u) : C.kept M b u := by
    by_contra p
    simp [term, ind, p] at hu
  have d := C.agree (a i hi) (a j hj) (a l hl) e
  have f := C.agree (a l hl) (a i hi) (a j hj) (fun s => g.rot (g.rot (e s)))
  exact fun s => C.proj _ _ _ (e s) (congrFun f s) (congrFun d s)

theorem bound (hw : ∀ i, 0 ≤ w i) (g : Symm G) :
    Q.price V (C.lifted w) ≤ G.price V w := by
  cases isEmpty_or_nonempty β with
  | inl h =>
    have e : ¬ ∃ i, 0 < C.lifted w i := by simp
    rw [Model.price, dite_eq_right e]; exact G.nonneg V w
  | inr h =>
    have hl (i : β) : 0 ≤ C.lifted w i := mul_nonneg
      (by split <;> norm_num) (hw _)
    apply remove_loss (G.nonneg V w)
    intro n
    let P := words Q n
    have a (k : ℕ) : P.price V (C.mean w k) ≤ G.price V w ^ n := by
      refine (price_mean V P (fun M i => 𝔼 b, C.term w M b i)
        (fun _ _ => mean_nonneg _ fun _ => C.term_pos w hw _ _ _)).trans ?_
      refine le_trans (mean_le fun M =>
        (price_mean V P (C.term w M) (C.term_pos w hw M)).trans
          (le_trans (mean_le fun b => C.upper w V hw g M b) (Fintype.expect_const _).le)) ?_
      exact (Fintype.expect_const _).le
    have b := (P.mono V (fun _ => Finset.sum_nonneg fun _ _ => C.mean_pos w hw _ _)
      (C.lower w (n := n) hw)).trans ((price_sum V P _ _ (C.mean_pos w hw)).trans
      (Finset.sum_le_sum (fun k _ => a k)))
    rw [P.scale V _ (by norm_num : (0 : ℝ) ≤ 1 / 4), price_words V Q hl] at b
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at b
    linarith only [b]

end Code
end Shannon.Layer.Tags
