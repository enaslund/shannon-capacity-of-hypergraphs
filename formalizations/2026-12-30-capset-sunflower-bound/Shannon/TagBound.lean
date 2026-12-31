module

public import Shannon.TagKernel

@[expose] public section

/-!
# Reading a tag only on selected letters

A reading at one position forces equality of the other two tags.
On a power, a common system of equations then recovers those two tags
at every erased position as well.
-/

noncomputable section
namespace Shannon.Layer.Tags
open Tensor Target Flags Active
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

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

def lifted (i : β) := (if C.read i then 1 else 1/2:ℝ) * w (C.letter i)
def erased (u : Fin n → β) := Finset.univ.filter fun i => ¬ C.read (u i)
def kept (M : Map n k) (b : Bits (k+1)) (u : Fin n → β) :=
  accept (C.erased u) (C.tag ∘ u) M b

lemma agree {M : Map n k} {b : Bits (k+1)} {u v t : Fin n → β}
    (hu : C.kept M b u) (hv : C.kept M b v) (ht : C.kept M b t)
    (e : ∀ i, G.H (C.letter (u i)) (C.letter (v i)) (C.letter (t i))) :
    C.tag ∘ v = C.tag ∘ t := by
  apply sub_eq_zero.mp
  apply hu.2.1
  · intro i hi
    simp [erased] at hi
    exact sub_eq_zero.mpr (C.pair _ _ _ (e i) hi)
  rw [map_sub,hv.2.2,ht.2.2,sub_self]

def term (M : Map n k) (b : Bits (k+1)) (u : Fin n → β) :=
  ind (C.kept M b u) * weight w (C.letter ∘ u)

lemma term_pos (hw : ∀ i, 0 ≤ w i) (M : Map n k) (b : Bits (k+1)) (u : Fin n → β) :
    0 ≤ C.term w M b u := by
  apply mul_nonneg _ (pos hw _)
  unfold ind; split <;> norm_num

def mean (k : ℕ) (u : Fin n → β) := 𝔼 M : Map n k, 𝔼 b, C.term w M b u

lemma mean_pos (hw : ∀ i, 0 ≤ w i) (k : ℕ) (u : Fin n → β) : 0 ≤ C.mean w k u :=
  mean_nonneg _ fun _ => mean_nonneg _ fun _ => C.term_pos w hw _ _ _

lemma lower (hw : ∀ i, 0 ≤ w i) (u : Fin n → β) :
    1/4 * weight (C.lifted w) u ≤ ∑ k ∈ Finset.range (n+1), C.mean w k u := by
  have e : weight (C.lifted w) u =
      (1/2)^(C.erased u).card * weight w (C.letter ∘ u) := by
    simp only [weight,lifted,Finset.prod_mul_distrib,Function.comp_apply]
    congr 1
    rw [← Finset.prod_const]
    simp only [erased,Finset.prod_filter,ite_not]
  rw [e,← mul_assoc]
  have hk : (C.erased u).card ∈ Finset.range (n+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using (C.erased u).card_le_univ))
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => C.mean w k u)
    (fun _ _ => C.mean_pos w hw _ _) hk)
  simp only [mean,term,kept,← Finset.expect_mul]
  exact mul_le_mul_of_nonneg_right (rate _ _ rfl) (pos hw _)

variable [Fintype ι] [Fintype β] (V : Global T)

lemma upper (hw : ∀ i, 0 ≤ w i) (g : Symm G) (M : Map n k) (b : Bits (k+1)) :
    (words Q n).price V (C.term w M b) ≤ (G.price V w)^n := by
  rw [← price_words V G hw]
  refine map_price V (pos hw) (fun u => C.letter ∘ u) ?_ ?_
  · intro i
    apply mul_le_of_le_one_left (pos hw _)
    unfold ind; split <;> norm_num
  intro i j l hi hj hl e
  have a (u : Fin n → β) (hu : 0 < C.term w M b u) : C.kept M b u := by
    by_contra p
    simp [term,ind,p] at hu
  have d := C.agree (a i hi) (a j hj) (a l hl) e
  have f := C.agree (a l hl) (a i hi) (a j hj) (fun s => g.rot (g.rot (e s)))
  exact fun s => C.proj _ _ _ (e s) (congrFun f s) (congrFun d s)

theorem bound (hw : ∀ i, 0 ≤ w i) (g : Symm G) :
    Q.price V (C.lifted w) ≤ G.price V w := by
  cases isEmpty_or_nonempty β with
  | inl h =>
    have e : ¬ ∃ i, 0 < C.lifted w i := by simp
    rw [Model.price,dite_eq_right e]; exact G.nonneg V w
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
    rw [P.scale V _ (by norm_num : (0:ℝ) ≤ 1/4),price_words V Q hl] at b
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at b
    linarith only [b]

end Code
end Shannon.Layer.Tags
