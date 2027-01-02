module

public import Shannon.Short
public import Shannon.Separation

/-!
# Signed words with binary coordinates and two tags

A tag digit is either a specified letter of the no-rainbow alphabet or
the whole fiber. We price the latter by a quotient, allowing independent
choices even on repeated visits to the same wildcard. A list of bit
positions lets different subtrees visit the positions in different orders.
-/

@[expose] public section
namespace Shannon.Marker
open scoped NNReal

def fits (x y z : Fin 4) :=
  x = 3 ∨ y = 3 ∨ z = 3 ∨ x = y ∨ y = z ∨ z = x

instance (x y z : Fin 4) : Decidable (fits x y z) := by unfold fits; infer_instance

def digit : Model (Fin 4) :=
  ⟨fits, fun _ => by unfold fits; simp⟩

abbrev Tag := Fin 4 × Fin 4

def fixed (s : Tag) : ℕ := (if s.1 = 3 then 0 else 1) + (if s.2 = 3 then 0 else 1)

structure Word where
  color : Fin 3
  mask : ℕ
  tag : Tag

def bit (m i : ℕ) : Fin 2 := if m.testBit i then 1 else 0

def labels (x y z : Word) :=
  Ak 2 x.color y.color z.color ∧ fits x.tag.1 y.tag.1 z.tag.1 ∧ fits x.tag.2 y.tag.2 z.tag.2

instance (x y z : Word) : Decidable (labels x y z) := by unfold labels; infer_instance

def read (s : List ℕ) (x y z : Word) :=
  labels x y z ∧ ∀ i ∈ s, Ak 1 (bit x.mask i) (bit y.mask i) (bit z.mask i)

lemma symm (s : List ℕ) : Symmetric3 (read s) := by
  have h : Symmetric3 fits := by
    constructor <;> intro x y z <;> unfold fits <;> grind
  constructor
  · rintro x y z ⟨⟨e,f,g⟩,k⟩
    exact ⟨⟨(arms_symm 2).left e, h.left f, h.left g⟩, fun i hi => (arms_symm 1).left (k i hi)⟩
  · rintro x y z ⟨⟨e,f,g⟩,k⟩
    exact ⟨⟨(arms_symm 2).right e, h.right f, h.right g⟩, fun i hi => (arms_symm 1).right (k i hi)⟩

noncomputable section

variable (V : Valuation)

def r := V.p⁻¹

lemma r_pos : 0 < r V := inv_pos.mpr V.p_pos

def pay (x : Fin 4) := if x = 3 then 1 else r V

lemma pay_nonneg (x : Fin 4) : 0 ≤ pay V x := by
  unfold pay
  split
  · exact zero_le_one
  · exact (r_pos V).le

lemma digit_unit : digit.price V (pay V) ≤ 1 := by
  let P := repeatModel.graph fun _ => r V
  have hP : V.val P = 1 := by
    have h := repeatModel.scale V (fun _ => 1) (r_pos V).le
    simp only [mul_one] at h
    exact h.trans (inv_mul_cancel₀ V.p_pos.ne')
  let fiber (i : Fin 4) (j : Fin 3) := i = 3 ∨ i.val = j.val
  suffices Has V P.host (fun _ => True) (digit.price V (pay V)) from this.total.trans_eq hP
  apply Has.gate digit (P := fiber) _ (fun _ _ _ => trivial)
  · intro i j k x y z hi hj hk e
    change x = y ∨ y = z ∨ z = x at e
    change fits i j k
    unfold fiber at *
    unfold fits
    grind [Fin.ext_iff]
  · intro i
    by_cases h : i = 3
    · rw [pay, ite_eq_left h, ← hP]
      exact (Has.full V P).weaken fun _ _ => .inl h
    · rw [pay, ite_eq_right h]
      exact Has.point ⟨i.val, by omega⟩ (.inr rfl) (r_pos V).le
        (Real.coe_toNNReal _ (r_pos V).le)

abbrev Inputs := ℕ → ℝ × ℝ

def Valid (w : Inputs) := ∀ i, 0 ≤ (w i).1 ∧ 0 ≤ (w i).2 ∧ V.B (w i).1 (w i).2 ≤ 1

variable (w : Inputs)

def factor (m i : ℕ) := if m.testBit i then (w i).2 else (w i).1

def mass (s : List ℕ) (m : ℕ) := (s.map (factor w m)).prod

@[simp] lemma mass_nil (m) : mass w [] m = 1 := rfl

lemma mass_cons (i s m) : mass w (i::s) m = factor w m i * mass w s m := rfl

lemma mass_permute {s t : List ℕ} (h : s.Perm t) (m) : mass w s m = mass w t m :=
  (h.map _).prod_eq

variable {V w}

lemma mass_nonneg (hw : Valid V w) (s m) : 0 ≤ mass w s m := by
  induction s with
  | nil => exact zero_le_one
  | cons i s ih =>
    rw [mass_cons]
    apply mul_nonneg _ ih
    unfold factor
    split
    · exact (hw i).2.1
    · exact (hw i).1

variable (V w) (a b : ℝ)

def board (s : List ℕ) : Host Word where
  H := read s
  diag _ := ⟨⟨(arms 2).diag _, digit.diag _, digit.diag _⟩, fun _ _ => (arms 1).diag _⟩
  w x := (if x.color = 0 then a else b) * mass w s x.mask * r V ^ fixed x.tag

lemma board_permute {s t : List ℕ} (h : s.Perm t) : board V w a b s = board V w a b t := by
  have hr : read s = read t := by
    funext x y z
    exact propext (by simp only [read, h.mem_iff])
  have hm : mass w s = mass w t := funext (mass_permute w h)
  unfold board
  congr
  rw [hm]

private def bits : List ℕ → Weighted
  | [] => Weighted.atom 1
  | i :: s => ((arms 1).graph ![(w i).1,(w i).2]).prod (bits s)

private def encode (m : ℕ) : (s : List ℕ) → (bits w s).Letter
  | [] => ()
  | i :: s => (bit m i, encode m s)

private lemma encode_rel (m n o : ℕ) (s : List ℕ)
    (h : (bits w s).H (encode w m s) (encode w n s) (encode w o s)) :
    ∀ i ∈ s, Ak 1 (bit m i) (bit n i) (bit o i) := by
  induction s with
  | nil => simp
  | cons i s ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl|e
    · exact h.1
    · exact ih h.2 j e

variable {V w a b}

private lemma encode_wt (hw : Valid V w) (m : ℕ) (s : List ℕ) :
    ((bits w s).mass (encode w m s) : ℝ) = mass w s m := by
  induction s with
  | nil => exact NNReal.coe_one
  | cons i s ih =>
    rw [mass_cons]
    change (((![(w i).1,(w i).2] (bit m i)).toNNReal *
      (bits w s).mass (encode w m s) : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_mul, ih]
    unfold bit factor
    split
    · rw [show ![(w i).1,(w i).2] 1 = (w i).2 by rfl, Real.coe_toNNReal _ (hw i).2.1]
    · rw [show ![(w i).1,(w i).2] 0 = (w i).1 by rfl, Real.coe_toNNReal _ (hw i).1]

private lemma bits_bound (hw : Valid V w) (s : List ℕ) : V.val (bits w s) ≤ 1 := by
  induction s with
  | nil => simp [bits]
  | cons i s ih =>
    rw [bits, V.multiply]
    exact (mul_le_of_le_one_left (V.nonneg _) (hw i).2.2).trans ih

/-- The host is dominated by A × Bⁿ × P² at normalized weights. -/
lemma bound {s : List ℕ} {v : ℝ} (hw : Valid V w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Has V (board V w a b s) (fun _ => True) v) : v ≤ V.F a b := by
  let A := (arms 2).graph ![a,b,b]
  let P := digit.graph (pay V)
  have hp : V.val P ≤ 1 := digit_unit V
  refine (h.bound (A.prod ((bits w s).prod (P.prod P)))
    (fun x => (x.color, encode w x.mask s, x.tag)) ?_ ?_).trans ?_
  · intro x y z _ _ _ e
    exact ⟨⟨e.1,e.2.2⟩, encode_rel w _ _ _ _ e.2.1⟩
  · rintro ⟨c,m,t⟩ _
    change (if c = 0 then a else b) * mass w s m * r V ^ fixed t ≤
      ((![a,b,b] c).toNNReal * ((bits w s).mass (encode w m s) *
        ((pay V t.1).toNNReal * (pay V t.2).toNNReal)) : ℝ≥0)
    have ht : r V ^ fixed t = pay V t.1 * pay V t.2 := by
      rw [fixed, pow_add]
      unfold pay
      split <;> split <;> simp
    have hc : ((![a,b,b] c).toNNReal : ℝ) = if c = 0 then a else b := by
      fin_cases c <;> simp [Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb]
    simp only [NNReal.coe_mul, encode_wt hw, Real.coe_toNNReal _ (pay_nonneg V _), ht, hc, mul_assoc]
    exact le_rfl
  · rw [V.multiply, V.multiply, V.multiply]
    exact mul_le_of_le_one_right (V.nonneg _) ((mul_le_of_le_one_left
      (mul_nonneg (V.nonneg _) (V.nonneg _)) (bits_bound hw s)).trans
      ((mul_le_of_le_one_left (V.nonneg _) hp).trans hp))

end
end Shannon.Marker
