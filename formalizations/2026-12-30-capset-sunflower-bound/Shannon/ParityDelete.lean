module

public import Shannon.ParityStep
public import Shannon.TritLine

@[expose] public section

/-!
# Removing a single word

The word to omit is zero on a specified set of unit trits and absent
elsewhere. Only one child of a split contains this word. At the first
marked trit keep one of the two signs. At the second marked trit use
the intact odd class on one sign and its punctured version on the
other. Convexity permits an ordinary symmetric ternary comparison.
-/

noncomputable section
namespace Shannon.Parity
open Tensor Target Region

def tip (L : Mask) : Word := fun i => if i ∈ L then 0 else 2

def punctured (D : Board) (J L : Mask) (k : Digit) := guard (part D J k) (· ≠ tip L)

abbrev Deleted {T} (V : Global T) (D : Board) (J L : Mask) (k : Digit) :=
  Has V (arena D J) (punctured D J L k)

variable {T : Graph} {V : Global T} {D : Board} {J L : Mask} {j : ℕ}
  {a b d : ℝ} {x : Word} {k : Digit}

lemma reduce (h : Deleted V D J L k a) (hb : 0 < b) (e : b ≤ a) : Deleted V D J L k b := by
  obtain ⟨_,G,hG,F⟩ := h
  exact ⟨hb,G,e.trans hG,F⟩

lemma tip_out (hn : j ∉ L) : clear j (tip L) = tip L := by
  simp only [clear,← show tip L j = 2 by simp [tip,hn],Function.update_eq_self]

lemma tip_in (hn : j ∉ L) : clear j (tip (insert j L)) = tip L := by
  funext i
  by_cases h : i = j
  · subst i
    simp [clear,tip,hn]
  simp [clear,tip,h]

private lemma keep (hn : j ∉ L) (h : lift D j 0 (part D J k) x) :
    guard (lift D j 0 (part D J k)) (· ≠ tip L) x := by
  refine ⟨h,?_⟩
  rintro rfl
  simpa [tip,bit,hn] using h.1

private lemma miss (hn : j ∉ L) (h : lift D j 1 (punctured D J L k) x) :
    guard (lift D j 1 (part D J k)) (· ≠ tip L) x :=
  ⟨⟨h.1,h.2.1,h.2.2.1⟩,fun e => h.2.2.2 (by rw [e,tip_out hn])⟩

theorem delete_odd (hj : j ∉ J) (hn : j ∉ L)
    (X : Deleted V D J L 1 d) (Y : Price V D J 2 b) :
    Deleted V D (insert j J) L 1 (S V ((D j).total*b) (d+(D j).total)) := by
  have W := present hj (fun _ e => e.1) (center V D J)
  rw [mul_one] at W
  exact guarded_odd hj
    ((absent hj (fun _ e => e.1.1) X).weaken fun _ => miss hn)
    ((present hj (fun _ e => e.1) Y).weaken fun _ => keep hn)
    (W.weaken fun _ => keep hn)

theorem delete_even (hj : j ∉ J) (hn : j ∉ L)
    (X : Price V D J 1 a) (Y : Deleted V D J L 2 d) :
    Deleted V D (insert j J) L 2 (S V ((D j).total*a) d) :=
  guarded_even hj
    ((present hj (fun _ e => e.1) X).weaken fun _ => keep hn)
    ((absent hj (fun _ e => e.1.1) Y).weaken fun _ => miss hn)

theorem delete_trit (hj : j ∉ J) (hn : j ∉ L) (ht : (D j).trit)
    (X : Price V D J 1 a) (Y : Deleted V D J L 2 d) :
    Deleted V D (insert j J) L 2 (K V ((D j).weight*a) ((D j).weight*a) d) := by
  refine guarded_trit hj ht ?_ ?_ ?_
  · refine (paint_price hj (t := 0) (Or.inr (Or.inl rfl)) (fun _ e => e.1) X).weaken
      fun x h => ⟨h,(keep hn h.bit_eq).2⟩
  · refine (paint_price hj (t := 1) (Or.inr (Or.inr ht)) (fun _ e => e.1) X).weaken
      fun x h => ⟨h,(keep hn h.bit_eq).2⟩
  · have H := paint_price hj (t := 2) (Or.inl rfl) (fun _ e => e.1.1) Y
    rw [show (D j).mass 2 = 1 by rfl,one_mul] at H
    exact H.weaken fun _ h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,(miss hn h.bit_eq).2⟩

theorem delete_first (hj : j ∉ J) (ht : (D j).trit)
    (X : Price V D J 1 a) (Y : Price V D J 2 b) :
    Deleted V D (insert j J) {j} 1 (S V ((D j).total*b) (a+(D j).weight)) := by
  refine guarded_odd hj ?_ ?_ ?_
  · refine (absent hj (fun _ e => e.1) X).weaken fun x h => ⟨h,?_⟩
    rintro rfl
    simpa [tip,bit] using h.1
  · refine (present hj (fun _ e => e.1) Y).weaken fun x h => ⟨h,?_⟩
    rintro rfl
    have m := h.2.2.2
    rw [show clear j (tip {j}) = tip ∅ from tip_in (Finset.notMem_empty _)] at m
    simp [tip,mask,kind] at m
  · have H := paint_price hj (t := 1) (Or.inr (Or.inr ht)) (fun _ e => e.1) (center V D J)
    change Has _ _ _ ((D j).weight*1) at H
    rw [mul_one] at H
    refine H.weaken fun x h => ⟨h.bit_eq,?_⟩
    rintro rfl
    simpa [tip] using h.1

private lemma mean (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    K V ((d+a)/2) ((d+a)/2) b ≤ K V d a b := by
  have h : K V ((d+a)/2) ((d+a)/2) b ≤ (1/2)*K V d a b + (1/2)*K V a d b := by
    apply ternary.mix V _ _ (by norm_num) (by norm_num)
    · intro i
      fin_cases i <;> simp <;> linarith
    all_goals intro i; fin_cases i <;> simp <;> positivity
  rw [Axial.Trit.swap V ha hd] at h
  linarith only [h]

theorem delete_second (hj : j ∉ J) (hn : j ∉ L) (ht : (D j).trit) (hw : (D j).weight = 1)
    (Z : Deleted V D J L 1 d) (X : Price V D J 1 a) (Y : Price V D J 2 b) :
    Deleted V D (insert j J) (insert j L) 2 (K V ((d+a)/2) ((d+a)/2) b) := by
  have ha := X.pos
  have hd := Z.pos
  refine reduce (guarded_trit hj ht ?_ ?_ ?_) (Axial.Trit.pos V (by positivity) _ _)
    (mean ha Y.pos hd)
  · have H := paint_price hj (t := 0) (Or.inr (Or.inl rfl)) (fun _ e => e.1.1) Z
    change Has _ _ _ ((D j).weight*d) at H
    rw [hw,one_mul] at H
    exact H.weaken fun _ h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,fun e => h.2.2.2 (by rw [e,tip_in hn])⟩
  · have H := paint_price hj (t := 1) (Or.inr (Or.inr ht)) (fun _ e => e.1) X
    change Has _ _ _ ((D j).weight*a) at H
    rw [hw,one_mul] at H
    refine H.weaken fun x h => ⟨h,?_⟩
    rintro rfl
    simpa [tip] using h.1
  · have H := paint_price hj (t := 2) (Or.inl rfl) (fun _ e => e.1) Y
    rw [show (D j).mass 2 = 1 by rfl,one_mul] at H
    refine H.weaken fun x h => ⟨h,?_⟩
    rintro rfl
    simpa [tip] using h.1

end Shannon.Parity
