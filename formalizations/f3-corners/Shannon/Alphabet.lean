module

public import Shannon.Lifts

@[expose] public section

/-!
# Encoding the first triangle

The integer part of the cyclic label can be translated by any zero-sum
triple of trits. Together with signs, axis permutations and six lattice
cosets this gives 648 copies of every group.
-/

namespace Shannon.TernaryCorner.Tiles
open Finset
noncomputable section

abbrev Copies := Spin × Fin 6 × Cell
abbrev Tag (N : ℕ) := Grid N × J × Copies
abbrev Letter (N : ℕ) := Tag N × J
theorem copies_card : Fintype.card Copies = 648 := by
  simp [Copies,Spin,Cell,J,Trit,Fintype.card_prod,ZMod.card]

variable {N : ℕ}
def tile (a : Letter N) : Tile := ((a.1.2.1,a.2),a.1.2.2.1)
def grid (a : Letter N) := a.1.1
def coset (a : Letter N) := a.1.2.2.2.1
def trans (a : Letter N) := a.1.2.2.2.2
def addend (w : Cell) : J → Trit := ![w.1,w.2,-(w.1+w.2)]
def carryBit (b : Bool) : Trit := if b then 1 else 0

def shift (a : Letter N) (j : J) :=
  addend (trans a) j - carryBit (isNeg (tile a) j)

def fraction (a : Letter N) (j : J) : Fin (size N) :=
  ⟨smallDigit (tile a) (grid a) (coset a) j, (smallDigit_spec _ _ _ _).2.2⟩

def splitDigit (N) : Trit × Fin (size N) ≃ Fin (3 * size N) := finProdFinEquiv

def digit (a : Letter N) (j : J) := splitDigit N (shift a j,fraction a j)

theorem digit_val (a : Letter N) (j : J) :
    (digit a j).val = (fraction a j).val + size N * (shift a j).val := rfl

theorem large (a : Letter N) (j : J) : 4 ≤ (fraction a j).val :=
  (smallDigit_spec _ _ _ _).2.1

theorem guard (a : Letter N) : 2 ≤ (digit a 2).val := by
  rw [digit_val]
  exact le_trans (by decide : 2 ≤ 4) ((large a 2).trans (Nat.le_add_right _ _))

private def high (w : Cell) (b : J → Bool) (j : J) :=
  (addend w j - carryBit (b j)).val + if b j then 1 else 0

private theorem carryOK : ∀ w b, (high w b 0 + high w b 1 + high w b 2) % 3 = 0 := by
  decide +kernel

theorem sums (a : Letter N) :
    ∃ k : J, (digit a 0).val + (digit a 1).val + (digit a 2).val =
      3 * size N * k.val := by
  let h := high (trans a) (isNeg (tile a))
  have d (i : J) : ((digit a i).val : ℤ) =
      position (tile a) (grid a) (coset a) i + size N * (h i : ℤ) := by
    rw [digit_val]
    simp only [fraction,(smallDigit_spec _ _ _ _).1,h,high,shift,Nat.cast_add,Nat.cast_mul]
    cases isNeg (tile a) i <;> norm_num; ring
  let K := h 0 + h 1 + h 2
  have k : K % 3 = 0 := carryOK _ _
  have e : (digit a 0).val + (digit a 1).val + (digit a 2).val = 3 * size N * (K/3) := by
    rw [show 3 * size N * (K/3) = size N * K by
      rw [mul_comm 3, mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero k)]]
    have z := position_zero (tile a) (grid a) (coset a)
    apply Int.ofNat_inj.mp
    simp only [K,Nat.cast_add,Nat.cast_mul,d]
    linarith
  have small : K/3 < 3 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (3 * size N))
    rw [← e]
    have := (digit a 0).isLt
    have := (digit a 1).isLt
    have := (digit a 2).isLt
    omega
  exact ⟨⟨K/3,small⟩,e⟩

theorem decode (a b : Letter N) (e₀ : digit a 0 = digit b 0) (e₁ : digit a 1 = digit b 1) :
    a = b := by
  have c (i) (h : digit a i = digit b i) :
      (size N : ℤ) ∣ position (tile a) (grid a) (coset a) i -
        position (tile b) (grid b) (coset b) i := by
    have l := congrArg Fin.val (congrArg Prod.snd ((splitDigit N).injective h))
    change smallDigit (tile a) (grid a) (coset a) i = smallDigit (tile b) (grid b) (coset b) i at l
    have e := congrArg (fun n : ℕ => (n : ℤ)) l
    rw [(smallDigit_spec _ _ _ _).1,(smallDigit_spec _ _ _ _).1] at e
    cases ha : isNeg (tile a) i <;> cases hb : isNeg (tile b) i <;> simp [ha,hb] at e <;>
      first | exact ⟨0,by linarith⟩ | exact ⟨1,by linarith⟩ | exact ⟨-1,by linarith⟩
  have h := recover (t := tile a) (u := tile b) (x := grid a) (y := grid b)
    (c := coset a) (d := coset b) (fun j => by
      fin_cases j
      · exact c 0 e₀
      · exact c 1 e₁
      · have z := position_zero (tile a) (grid a) (coset a)
        have w := position_zero (tile b) (grid b) (coset b)
        convert dvd_neg.mpr (dvd_add (c 0 e₀) (c 1 e₁)) using 1
        change position _ _ _ 2 - position _ _ _ 2 = _
        linarith)
  have recoverShift (i) (h' : digit a i = digit b i) : addend (trans a) i = addend (trans b) i := by
    have z : shift a i = shift b i := congrArg Prod.fst ((splitDigit N).injective h')
    rw [shift,shift,h.1] at z
    simp only [sub_eq_add_neg] at z
    exact add_right_cancel z
  have hq : trans a = trans b := Prod.ext (recoverShift 0 e₀) (recoverShift 1 e₁)
  exact Prod.ext (Prod.ext h.2.1 (Prod.ext (congrArg (fun z => z.1.1) h.1)
    (Prod.ext (congrArg Prod.snd h.1) (Prod.ext h.2.2 hq)))) (congrArg (fun z => z.1.2) h.1)

theorem adjusted (a : Letter N) (j c) :
    ∃ d : Fin (size N), (splitDigit N).symm (adjust (digit a j) j c) = (shift a j,d) ∧
      |Mesh.endpt d - centered (tile a) (grid a) j| ≤ 40 / (N:ℝ) := by
  let k := if j = (2:J) then (c:J).val else 0
  have l : k ≤ 2 := by unfold k; split <;> omega
  refine ⟨⟨(fraction a j).val-k,lt_of_le_of_lt (Nat.sub_le _ _) (fraction a j).isLt⟩,?_,
    close (tile a) (grid a) (coset a) j k l⟩
  apply (splitDigit N).symm_apply_eq.mpr
  apply Fin.ext
  change (digit a j).val-k = (fraction a j).val-k + size N * (shift a j).val
  rw [digit_val]
  have := large a j
  omega

/-- Translate and orient the physical trits exactly as in the digits. -/
def symbol (a : Letter N) (r : Triple) (j : J) : Trit :=
  (if (tile a).2.1 then -r.val (spin (tile a).2 j) else r.val (spin (tile a).2 j)) -
  addend (trans a) j

theorem zero_symbol (a : Letter N) (r : Triple) :
    symbol a r 0 + symbol a r 1 + symbol a r 2 = 0 := by
  let e := spin (tile a).2
  have z : r.val (e 0) + r.val (e 1) + r.val (e 2) = 0 := by
    rw [← Fin.sum_univ_three (fun j => r.val (e j)),Equiv.sum_comp e r.val,Fin.sum_univ_three]
    exact r.property
  unfold e at z
  unfold symbol
  cases (tile a).2.1 <;> simp [addend]
  · linear_combination z
  · linear_combination -z

theorem symbol_inj (a : Letter N) (r s : Triple) (j) (h : symbol a r j = symbol a s j) :
    r.val (spin (tile a).2 j) = s.val (spin (tile a).2 j) := by
  unfold symbol at h
  cases e : (tile a).2.1 <;> simpa [e] using h

abbrev continuation (f : Density) (a : Letter N) :=
  turn (spin (tile a).2) (liftGame (law f (tile a).1 (Mesh.point (grid a))))

theorem own {f : Density} (hf : Reflects f) (a : Letter N) (r : Triple) (j) :
    f (symbol a r j + shift a j) (centered (tile a) (grid a) j) =
      law f (tile a).1 (Mesh.point (grid a)) (spin (tile a).2 j) (r.val (spin (tile a).2 j)) := by
  rw [oriented,law,symbol,shift,carryBit,isNeg]
  cases (tile a).2.1 <;> cases negative (tile a).1 (spin (tile a).2 j) <;>
    simp [hf _ _] <;> congr 1 <;> ring

end
end Shannon.TernaryCorner.Tiles
