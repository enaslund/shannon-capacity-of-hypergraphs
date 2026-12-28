module

public import Shannon.Alternative
public import Shannon.Paired
public import Shannon.FlowerLayout
public import Shannon.FlowerQuad

@[expose] public section

/-!
# Sources for mixed products

The source word stores orientation in its low bit, a three-bit input kind,
a 12-bit contact index, and then the selectors for the internal gates.
All sources have at least one positive letter.
-/

namespace Shannon.Flower.Wide
open Tensor Target Schedule

namespace Book
variable (b : Book)

def prime : Offer := ⟨1,b.point 0,b.point 1,b.sixCost⟩

def factor (i j : ℕ) (g : Gates) : Offer :=
  match i with
  | 0 => ⟨1,1,1,b.inv 2⟩
  | 1 => ⟨6,b.sun (g 0) 1 10,10,b.inv 0⟩
  | 2 => b.prime
  | 3 => ⟨b.point (b.sx j),b.point (b.sy j),b.point (b.sz j),1⟩
  | 4 => ⟨b.point (b.ty j),b.point (b.tx j),.idle,1⟩
  | 5 => ⟨.idle,1,1,1⟩
  | _ => b.single j g

def source (k : ℕ) : Offer :=
  (b.factor (k/2%8) (k/16%4096) (gates (k/65536))).orient k

end Book

namespace Panel

private lemma rough {T : Graph} (V : Global T) :
    A V 6 (S V 1 10) 10 ≤ shellCost V 6 1 10 := by
  let B := marked 6 1 10
  have hw (i) : 0 < B.w i := by fin_cases i <;> norm_num [B,marked]
  let v := fun _ : ℕ => (1:ℝ)
  have hv : ∀ i, 0 < v i := fun _ => zero_lt_one
  have k := (shell_start V v hv (by norm_num : (0:ℝ) < 6) zero_lt_one
    (by norm_num : (0:ℝ) < 10) 0).1
  have t := Base.close_arm hv hw (Base.empty_role 0 (hw 0) ∅ none) k
    (Base.empty_role 3 (hw 3) ∅ none)
  rw [Finset.prod_empty,one_mul] at t
  rw [ordered_value V _ _ (by norm_num : (0:ℝ) < 10)]
  exact t

private lemma opposite {T : Graph} (V : Global T) : A V 0 1 1 ≤ 1 := by
  conv_rhs => rw [← Binary.atom_price V 1 zero_lt_one]
  refine signed.of_active V _ (fun _ => ()) ?_ ?_
  · have hn (i : {i // (0 : ℝ) < ![0,1,1] i}) : i.val ≠ 0 := by
      intro e
      have j := i.property
      rw [e] at j
      exact lt_irrefl _ j
    exact fun i j k _ => .inr (.inl ⟨hn i,hn j,hn k⟩)
  · rintro ⟨i,h⟩
    fin_cases i
    · exact (lt_irrefl _ h).elim
    · rfl
    · rfl

variable {b : Book} (M : Panel b)

lemma prime : M.Active b.prime := by
  refine ⟨_,_,_,_,⟨M.one,M.p,M.q,M.sixCost⟩,.inl zero_lt_one,?_⟩
  rw [mul_inv_le_iff₀ (pow_pos (Axial.sp _ zero_lt_one) 6),one_mul]
  exact M.g.prime

lemma factor (i j : ℕ) (g : Gates) : M.Active (b.factor i j g) := by
  match i with
  | 0 =>
    refine ⟨_,_,_,_,⟨M.one,M.one,M.one,M.unitInv⟩,.inl zero_lt_one,?_⟩
    exact (mul_inv_cancel₀ ((zero_lt_one.trans_le
      (signed.lower M.V ![1,1,1] 0)).ne')).le
  | 1 =>
    refine ⟨_,_,_,_,⟨M.six,M.sun _ M.one M.ten,M.ten,M.pInv⟩,.inl (by norm_num),?_⟩
    rw [mul_inv_le_iff₀ (zero_lt_one.trans_le M.g.pP),one_mul]
    exact (rough _).trans M.g.hP
  | 2 => exact M.prime
  | 3 =>
    refine ⟨_,_,_,_,⟨M.a j,M.c j,M.d j,M.one⟩,.inl (M.s j).xp,?_⟩
    rw [mul_one,(M.s j).unit]
  | 4 =>
    refine ⟨_,_,_,_,⟨M.y j,M.x j,M.zero,M.one⟩,.inl (M.t j).yp,?_⟩
    rw [mul_one]
    exact (Adm.A_binary _ (M.t j).xp.le (M.t j).yp.le).trans_eq (M.t j).unit
  | 5 =>
    refine ⟨_,_,_,_,⟨M.zero,M.one,M.one,M.one⟩,.inr (.inl zero_lt_one),?_⟩
    rw [mul_one]
    exact opposite _
  | _+6 => exact M.single _ _

lemma source (k : ℕ) : M.Active (b.source k) := (M.factor _ _ _).orient k

end Panel
end Shannon.Flower.Wide
