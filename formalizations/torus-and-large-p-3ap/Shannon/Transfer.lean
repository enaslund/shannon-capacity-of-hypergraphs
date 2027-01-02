module

public import Shannon.Values

@[expose] public section

/-!
# Finite transfer with signed rows

A row uses letters 0 to J in increasing order. A carry always has
a high letter in the middle and ordinary letters at the endpoints.
The change of roles is implemented on the whole tail by x ↦ -1-2x.
The cross condition excludes sums of three tails equal to -1.
-/

namespace Shannon.Signed
open Finset
noncomputable section

variable {m k n : ℕ} {I : Type}

structure Rule (k : ℕ) (I : Type) where
  J : I → ℕ
  bound : ∀ i, 2 * J i ≤ 3*k+1
  next : ∀ i, Fin (J i + 1) → I
  Q : I → I → I → Prop
  short : ∀ {i j l}, Q i j l → J i + J j + J l ≤ 3*k
  pass : ∀ {i j l}, Q i j l → ∀ a b c, a.val + b.val + c.val = 2*k →
    Q (next i a) (next j b) (next l c)
  carry : ∀ i a b c, a.val + c.val = 2*k+1 + 2*b.val →
    Q (next i a) (next i b) (next i c)

abbrev Word (m n : ℕ) := Fin n → ZMod m

def read (k J j : ℕ) (x : Word m n) : Word m n :=
  if k+j < J then -1-(x+x) else x

lemma surj [NeZero m] (hm : Odd m) (k J j : ℕ) :
    Function.Surjective (read (m := m) (n := n) k J j) := by
  apply Finite.surjective_of_injective
  intro x y e
  unfold read at e
  split at e
  · have he := sub_right_injective e
    exact funext fun i => odd_cancel hm _ _ (congrFun he i)
  · exact e

lemma read_ap {x y z : Word m n} (k J j : ℕ) (h : x + z = y + y) :
    read k J j x + read k J j z = read k J j y + read k J j y := by
  unfold read
  split
  · rw [sub_add_sub_comm,sub_add_sub_comm, add_add_add_comm x x z z,h]
  · exact h

def prepend (j : ℕ) (x : Word m n) : Word m (n+1) := Fin.cons (j : ZMod m) x

lemma carry_eq (u v m : ℕ) (hu : u < 2*m) (hv : v < m) (h : (u : ZMod m) = v) :
    u = v ∨ u = m + v := by
  have e : u % m = v % m := (ZMod.natCast_eq_natCast_iff ..).mp h
  rw [Nat.mod_eq_of_lt hv] at e
  rcases lt_or_ge u m with h'|h'
  · exact .inl ((Nat.mod_eq_of_lt h').symm.trans e)
  · rw [Nat.mod_eq_sub_mod h', Nat.mod_eq_of_lt (by omega)] at e
    omega

namespace Rule
variable (D : Rule k I)

def Safe (A : I → Set (Word m n)) : Prop :=
  ∀ ⦃i j l⦄, D.Q i j l → ∀ x ∈ A i, ∀ y ∈ A j, ∀ z ∈ A l, x+y+z ≠ -1

def extend (A : I → Set (Word m n)) (i : I) : Set (Word m (n+1)) :=
  {w | ∃ (j : Fin (D.J i + 1)) (x : Word m n),
    w = prepend j.val x ∧ read k (D.J i) j.val x ∈ A (D.next i j)}

lemma safe_extend (e : m = 2*k+1) {A : I → Set (Word m n)} (h : D.Safe A) :
    D.Safe (D.extend A) := by
  rintro i j l hh _ ⟨a,x,rfl,hx⟩ _ ⟨b,y,rfl,hy⟩ _ ⟨c,z,rfl,hz⟩ he
  have hs := D.short hh
  have h₀ := congrFun he 0
  have hu : ((2*k : ℕ) : ZMod m) = -1 := by
    rw [eq_neg_iff_add_eq_zero,← Nat.cast_succ, Nat.succ_eq_add_one,← e, ZMod.natCast_self]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.one_apply,prepend,Fin.cons_zero,
    ← Nat.cast_add,← hu] at h₀
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have ht : a.val+b.val+c.val = 2*k := by
    rcases carry_eq _ _ _ (by omega) (by omega) h₀ with hh'|hh' <;> omega
  rw [read,ite_eq_right (by omega)] at hx hy hz
  apply h (D.pass hh a b c ht) x hx y hy z hz
  exact funext fun t => congrFun he t.succ

lemma ordered (e : m = 2*k+1) {A : I → Set (Word m n)} (h : D.Safe A)
    (i : I) (a b c : Fin (D.J i+1)) {x y z : Word m n}
    (hx : read k (D.J i) a.val x ∈ A (D.next i a))
    (hy : read k (D.J i) b.val y ∈ A (D.next i b))
    (hz : read k (D.J i) c.val z ∈ A (D.next i c))
    (he : prepend a.val x + prepend c.val z = prepend b.val y + prepend b.val y) :
    a.val < b.val ∨ c.val < b.val ∨ (a = b ∧ b = c) := by
  by_cases hab : a.val < b.val
  · exact .inl hab
  by_cases hcb : c.val < b.val
  · exact .inr (.inl hcb)
  have h₀ := congrFun he 0
  simp only [Pi.add_apply, prepend, Fin.cons_zero,← Nat.cast_add] at h₀
  have hM := D.bound i
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  by_cases hb' : m ≤ b.val + b.val
  · have hca : a.val + c.val = b.val + b.val := by
      have hp : (a.val+c.val - m : ℕ) ≡ b.val+b.val - m [MOD m] :=
        Nat.ModEq.sub (by omega) hb' ((ZMod.natCast_eq_natCast_iff ..).mp h₀) (Nat.ModEq.refl _)
      have := hp.eq_of_lt_of_lt (by omega) (by omega)
      omega
    exact .inr (.inr ⟨Fin.ext (by omega),Fin.ext (by omega)⟩)
  rcases carry_eq _ _ _ (by omega) (by omega) h₀ with ht|ht
  · exact .inr (.inr ⟨Fin.ext (by omega),Fin.ext (by omega)⟩)
  have ht' : a.val+c.val = 2*k+1+2*b.val := by omega
  rw [read,ite_eq_right (by omega)] at hx hz
  rw [read,ite_eq_left (by omega)] at hy
  exfalso
  apply h (D.carry i a b c ht') x hx _ hy z hz
  have hp : x + z = y + y := funext fun t => congrFun he t.succ
  rw [add_right_comm, hp]
  abel

variable [NeZero m]

lemma mass (V : Valuation) (e : m = 2*k+1) {A : I → Set (Word m n)}
    (h : D.Safe A) (i : I) :
    ∑ j, V.Vset (A (D.next i j)) ≤ V.Vset (D.extend A i) := by
  have hm : Odd m := ⟨k,e⟩
  choose inv hinv using fun (j : Fin (D.J i+1)) (x : Word m n) =>
    surj hm k (D.J i) j.val x
  let B := fun j => restrict (A (D.next i j))
  let f : ∀ j, B j → restrict (D.extend A i) :=
    fun j x => ⟨prepend j.val (inv j x.val),j,_,rfl,(hinv j x.val).symm ▸ x.property⟩
  apply V.quotient (G := restrict (D.extend A i)) (B := B) (f := f) (r := Fin.val)
  constructor
  · intro j x y z he
    have hut : inv j x.val + inv j z.val = inv j y.val + inv j y.val :=
      funext fun t => congrFun he t.succ
    have hr := read_ap k (D.J i) j.val hut
    rw [hinv,hinv,hinv] at hr
    exact hr
  · intro a b c x y z he
    exact D.ordered e h i a b c
      (by rw [hinv]; exact x.property) (by rw [hinv]; exact y.property)
      (by rw [hinv]; exact z.property) he

/-- The growth test requires only a nonnegative subeigenvector. -/
theorem growth [Fintype I] (hk : 0 < k) (e : m = 2*k+1) {q : ℝ} (hq : 0 ≤ q)
    (v : I → ℕ) (hv : ∃ i, 0 < v i)
    (step : ∀ i, q * v i ≤ ∑ j, (v (D.next i j) : ℝ)) :
    q ≤ capacity (P m) := by
  obtain ⟨V,hV⟩ := Valuation.exists_at (cyclic m)
  change V.val (cyclic m) = capacity (P m) at hV
  let B := ∑ i, v i
  have hB : 0 ≤ (B:ℝ) := by positivity
  have grow (n : ℕ) : ∃ A : I → Set (Word m (n+1)), D.Safe A ∧
      ∀ i, q^n * v i ≤ B * V.Vset (A i) := by
    induction n with
    | zero =>
      refine ⟨fun _ => {0},?_,fun i => ?_⟩
      · rintro i j l _ _ rfl _ rfl _ rfl h
        have : Fact (1 < m) := ⟨by omega⟩
        have he := congrFun h 0
        simp at he
      · have : Nonempty (restrict ({0} : Set (Word m 1))) := ⟨⟨0,rfl⟩⟩
        have h₁ : 1 ≤ V.Vset ({0} : Set (Word m 1)) := V.one_le _
        rw [pow_zero,one_mul]
        refine le_trans ?_ (le_mul_of_one_le_right hB h₁)
        exact_mod_cast single_le_sum (fun j _ => Nat.zero_le (v j)) (mem_univ i)
    | succ n ih =>
      obtain ⟨A,hA,h⟩ := ih
      refine ⟨D.extend A,D.safe_extend e hA,fun i => ?_⟩
      rw [pow_succ,mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left (step i) (pow_nonneg hq n))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.mass V e hA i) hB)
      rw [mul_sum,mul_sum]
      exact sum_le_sum fun j _ => h _
  have hT := one_le_capacity (P_diag m)
  have hU : capacity (P m) ≤ m := by
    rw [← hV]
    apply (V.bounds _).2.trans
    exact le_of_eq (congrArg Nat.cast (ZMod.card m))
  apply DirectedOrder.remove_linear (zero_lt_one.trans_le hT) (B*m)
  intro n hn
  obtain ⟨A,_,h⟩ := grow n
  obtain ⟨i,hi⟩ := hv
  have hm : V.Vset (A i) ≤ V.val ((cyclic m).vec (n+1)) :=
    V.mono (G := restrict (A i)) (F := (cyclic m).vec (n+1)) (f := fun x => x.val)
      (fun _ _ _ he => funext he)
  rw [V.vec,hV,pow_succ] at hm
  apply le_trans (le_mul_of_one_le_right (pow_nonneg hq n)
    (show 1 ≤ (v i : ℝ) by exact_mod_cast hi))
  apply le_trans (h i)
  apply le_trans (mul_le_mul_of_nonneg_left hm hB)
  rw [mul_left_comm, mul_comm ((capacity (P m))^n), Nat.cast_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (zero_le_one.trans hT) _)
  have n₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_left hU hB).trans ((le_mul_of_one_le_left
    (by positivity) n₁).trans (le_add_of_nonneg_right zero_le_one))

end Rule
end
end Shannon.Signed
