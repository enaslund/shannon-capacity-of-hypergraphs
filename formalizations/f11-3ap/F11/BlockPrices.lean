module

public import F11.Blocks

/-! Values of physical blocks, including the free last coordinate of a short block. -/

@[expose] public section
noncomputable section
namespace Shannon.F11

inductive Kind
  | point | a | b | d | short
  deriving DecidableEq

def Block.kind : Block → Kind
  | .short => .short
  | .full i _ _ => if i = 13 then .a else if i = 11 then .b else if i = 12 then .d else .point

def factor (a b d q : ℝ) : Kind → ℝ
  | .point => 1
  | .a => a
  | .b => b
  | .d => d
  | .short => q

variable (V : Prices)
abbrev fee (q : ℝ) (e : Block) := factor (price V A) (price V B) (price V D) q e.kind

private lemma positive_axis (i : ℕ) : 1 ≤ price V (alphabet i) := by
  obtain ⟨x,hx⟩ : (alphabet i).Nonempty := by
    unfold alphabet digits
    split <;> simp
  have h := value_mono V digit (Finset.singleton_subset_iff.mpr hx)
  rwa [value_single] at h

lemma fee_pos {q : ℝ} (hq : 0 < q) (e : Block) : 0 < fee V q e := by
  unfold fee
  cases e.kind with
  | point => exact one_pos
  | short => exact hq
  | _ => exact one_pos.trans_le (positive_axis _ _)

lemma capacity_pos : 0 < capacity P11 :=
  one_pos.trans_le (one_le_capacity (fun _ => rfl))

private lemma split_last {x y z : Word} {a b c : F}
    (l : x.length = y.length) (m : x.length = z.length)
    (h : AP (x ++ [a]) (y ++ [b]) (z ++ [c])) : AP x y z ∧ P11 a b c := by
  induction x generalizing y z with
  | nil =>
    cases y <;> cases z <;> simp_all [AP,Each]
  | cons i x ih =>
    cases y <;> cases z <;> simp at l m
    obtain ⟨h₁,h₂⟩ := ih l m h.2
    exact ⟨⟨h.1,h₁⟩,h₂⟩

private lemma unscale {i : ℕ} (hi : coeff i ≠ 0) {x y z : Word}
    (h : AP (scale (coeff i) x) (scale (coeff i) y) (scale (coeff i) z)) : AP x y z := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have ne : (coeff i : F) ≠ 0 := by
    intro e
    apply hi
    simpa [coeff,ZMod.val_natCast] using congrArg ZMod.val e
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp_all [AP,Each,scale]
  | cons a x ih =>
    cases y <;> cases z <;> simp only [AP,Each,scale,List.map_cons,List.map_nil] at h
    refine ⟨?_,ih h.2⟩
    apply mul_left_cancel₀ ne
    rw [mul_add,mul_add]
    exact h.1

lemma block_value {X : ℕ → Language} {m : ℕ} (hm : ∀ i, ∀ w ∈ X i, w.length = m)
    {e : Block} (hi : coeff e.tag ≠ 0) :
    fee V (capacity P11) e * size V (X e.dest) ≤ size V (Block.words X e) := by
  cases e with
  | short =>
    change capacity P11 * size V (X 17) ≤ _
    rw [mul_comm,← exact_price V,← value_prod]
    refine value_map V _ _ (fun t => 6 :: 2 :: (t.1 ++ [t.2])) ?_ ?_
    · intro t ht
      obtain ⟨a,b⟩ := Finset.mem_product.mp ht
      exact Finset.mem_image₂.mpr ⟨_,a,_,b,rfl⟩
    · intro t ht u hu v hv h
      have H {x} (hx : x ∈ X 17 ×ˢ (Finset.univ : Finset F)) :=
        hm _ _ (Finset.mem_product.mp hx).1
      exact split_last ((H ht).trans (H hu).symm) ((H ht).trans (H hv).symm) h.2.2
  | full a p i =>
    have le : fee V (capacity P11) (.full a p i) ≤ price V (alphabet a) := by
      simp only [fee,Block.kind]
      split_ifs <;> subst_vars <;> first | exact le_rfl | exact positive_axis _ _
    refine (mul_le_mul_of_nonneg_right le (value_nonneg _ _ _)).trans ?_
    change price V (alphabet a) * size V (X (state i)) ≤ _
    rw [← value_prod]
    refine value_map V _ _
      (fun t => (p.offset t.1).write (scale (coeff i) t.2)) ?_ ?_
    · intro t ht
      obtain ⟨a,b⟩ := Finset.mem_product.mp ht
      exact Finset.mem_image₂.mpr ⟨_,a,_,b,rfl⟩
    · intro t _ u _ v _ h
      refine ⟨?_,unscale hi h.2.2.2⟩
      have eq : p.y+t.1+(p.y+v.1) = p.y+u.1+(p.y+u.1) := h.2.1
      change t.1 + v.1 = u.1 + u.1
      linear_combination eq

end Shannon.F11
