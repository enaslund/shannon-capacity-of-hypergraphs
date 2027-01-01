module

public import F7.Value
public import Mathlib.Tactic.LinearCombination

/-! # Words, common multipliers and zero sums -/

@[expose] public section
namespace Shannon.Seven
open Tensor

abbrev Word := List F

/-- Require equal lengths, with the given equation in each coordinate. -/
def Each (R : Weak F) : Weak Word
  | [], [], [] => True
  | a :: x, b :: y, c :: z => R a b c ∧ Each R x y z
  | _, _, _ => False

def sum0 : Weak F := fun x y z => x + y + z = 0

instance fieldSite : Site F where
  ap := P73
  refl _ := rfl
  len _ := 1

instance wordSite : Site Word where
  ap := Each P73
  refl x := by induction x with
    | nil => trivial
    | cons a x ih => exact ⟨rfl, ih⟩
  len := List.length

/-- Besides ordinary progressions, a suffix can be tested for zero sum.
The third law is the change of equation at a signed prefix. -/
class Signed (α : Type) [Site α] where
  zero : Weak α
  dil : F → α → α
  length : ∀ c x, len (dil c x) = len x
  cancel : ∀ {c : F}, c ≠ 0 → ∀ {x y z}, ap (dil c x) (dil c y) (dil c z) → ap x y z
  transfer : ∀ {a b : F}, a ≠ 0 → a = -2*b → ∀ {x y z},
    ap (dil a x) (dil b y) (dil a z) → zero x y z
  pull : ∀ {c : F}, c ≠ 0 → ∀ {x y z}, zero (dil c x) (dil c y) (dil c z) → zero x y z

export Signed (dil)
def ZeroSum {α : Type} [Site α] [Signed α] : Weak α := Signed.zero

scoped instance : Fact (Nat.Prime 7) := ⟨by decide⟩

instance fieldSigned : Signed F where
  zero := sum0
  dil c x := c * x
  length _ _ := rfl
  cancel hc x y z h := by
    change _ * x + _ * z = _ * y + _ * y at h
    rw [← mul_add, ← mul_add] at h
    exact mul_left_cancel₀ hc h
  transfer ha e x y z h := by
    change _ * x + _ * z = _ * y + _ * y at h
    apply (mul_eq_zero.mp (show _ * (x + y + z) = (0 : F) from ?_)).resolve_left ha
    rw [e] at h ⊢
    linear_combination h
  pull hc x y z h := by
    unfold sum0 at h
    rw [← mul_add, ← mul_add] at h
    exact (mul_eq_zero.mp h).resolve_left hc

lemma Each.pull {P Q : Weak F} {a b c : F} {x y z : Word}
    (step : ∀ i j k, P (a*i) (b*j) (c*k) → Q i j k)
    (h : Each P (x.map (a*·)) (y.map (b*·)) (z.map (c*·))) :
    Each Q x y z := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> exact h
  | cons i x ih =>
    cases y <;> cases z
    · exact h
    · exact h
    · exact h
    · exact ⟨step _ _ _ h.1, ih h.2⟩

instance wordSigned : Signed Word where
  zero := Each sum0
  dil c x := x.map (c*·)
  length _ _ := List.length_map _
  cancel hc _ _ _ h := Each.pull (P := P73) (fun _ _ _ => Signed.cancel (α := F) hc) h
  transfer ha e _ _ _ h :=
    Each.pull (P := P73) (fun _ _ _ => Signed.transfer (α := F) ha e) h
  pull hc _ _ _ h := Each.pull (P := sum0) (fun _ _ _ => Signed.pull (α := F) hc) h

instance {α β : Type} [Site α] [Site β] [Signed α] [Signed β] : Signed (α × β) where
  zero x y z := ZeroSum x.1 y.1 z.1 ∧ ZeroSum x.2 y.2 z.2
  dil c x := (dil c x.1, dil c x.2)
  length _ _ := congrArg₂ Nat.add (Signed.length ..) (Signed.length ..)
  cancel hc _ _ _ h := ⟨Signed.cancel hc h.1, Signed.cancel hc h.2⟩
  transfer ha e _ _ _ h := ⟨Signed.transfer ha e h.1, Signed.transfer ha e h.2⟩
  pull hc _ _ _ h := ⟨Signed.pull hc h.1, Signed.pull hc h.2⟩

@[simp] theorem len_word (x : Word) : len x = x.length := rfl

@[simp] theorem len_prod {α β : Type} [Site α] [Site β] (x : α) (y : β) :
    len (x,y) = len x + len y := rfl

theorem ap_cons {i j k : F} {x y z : Word} :
    ap (i :: x) (j :: y) (k :: z) ↔ P73 i j k ∧ ap x y z := Iff.rfl

theorem zero_cons {i j k : F} {x y z : Word} :
    ZeroSum (i :: x) (j :: y) (k :: z) ↔ sum0 i j k ∧ ZeroSum x y z := Iff.rfl

theorem ap_suffix (p : Word) {x y z : Word} (h : ap (p ++ x) (p ++ y) (p ++ z)) :
    ap x y z := by
  induction p with
  | nil => exact h
  | cons _ _ ih => exact ih h.2

theorem dil_cons (a i : F) (x : Word) :
    dil a (i :: x) = a*i :: dil a x := rfl

theorem dil_one (x : Word) : dil 1 x = x := by
  change x.map (1 * ·) = x
  simp

theorem dil_mul (a b : F) (x : Word) : dil a (dil b x) = dil (a*b) x := by
  change (x.map (b * ·)).map (a * ·) = x.map (a*b * ·)
  simp [Function.comp_def, mul_assoc]

theorem dil_size (a : F) (x : Word) : (dil a x).length = x.length :=
  Signed.length a x

noncomputable section
namespace Market

def digit := tensor target (unit 1)
def either (a b : Graph) : Graph :=
  ⟨a.val.pair false b.val, by
    obtain ⟨x, hx⟩ := a.property
    exact ⟨Sum.inl x, hx⟩⟩

variable (M : Market)

theorem digit_value : M.V.val digit < 1 := by
  rw [digit, M.tensor_value, M.unit_value, pow_one, mul_comm]
  exact M.small

instance : Limited M F where
  bound := by
    refine ⟨_, (M.V.pos digit).le, ?_⟩
    intro ι fi ni f
    refine M.V.transport _ _ ⟨fun i => (f i, ()), fun _ _ _ h => h.1, ?_⟩
    intro i
    exact one_mul _

theorem letter : M.price (Set.univ : Set F) < 1 := by
  apply lt_of_le_of_lt _ M.digit_value
  refine M.upper (M.V.pos _).le ?_
  intro ι fi ni f _
  exact M.V.transport _ _ ⟨fun i => (f i, ()), fun _ _ _ h => h.1, fun _ => one_mul _⟩

/-- Separate empty words, then read one letter and recur on the tails. -/
theorem peel {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Word) :
    M.V.val (sample f) ≤ 1 + M.V.val digit * M.V.val (sample (fun i => (f i).tail)) := by
  let R := sample (fun i => (f i).tail)
  let G := either (unit 0) (tensor digit R)
  have val : M.V.val G = 1 + M.V.val digit * M.V.val R := by
    rw [M.V.additive (unit 0) (tensor digit R) G rfl, M.unit_value, pow_zero, M.tensor_value]
  rw [← val]
  let send (i : ι) (w : Word) : G.val.Letter :=
    match w with
    | [] => Sum.inl ()
    | a :: _ => Sum.inr ((a, ()), i)
  refine M.V.transport _ _ ⟨fun i => send i (f i), ?_, ?_⟩
  · intro i j k h
    change ι at i j k
    change G.val.H (send i (f i)) (send j (f j)) (send k (f k)) at h
    change ap (f i) (f j) (f k)
    cases ei : f i <;> cases ej : f j <;> cases ek : f k <;>
      simp [G, R, either, Weighted.pair, tensor, digit, Weighted.prod, sample, target,
        unit, Weighted.atom, send, ei, ej, ek, Each, Site.ap] at h ⊢
    exact ⟨h.1, h.2⟩
  · intro i
    change ι at i
    change G.val.mass (send i (f i)) = δ.toNNReal ^ (f i).length
    cases e : f i <;>
      simp [G, R, either, Weighted.pair, tensor, digit, Weighted.prod, sample, target,
        unit, Weighted.atom, send, e, pow_succ']

instance : Limited M Word where
  bound := by
    let d := M.V.val digit
    have hd : 0 < 1 - d := sub_pos.mpr M.digit_value
    let r := 1 / (1 - d)
    have hr : 0 < r := one_div_pos.mpr hd
    refine ⟨r, hr.le, ?_⟩
    intro ι fi ne f
    suffices h : ∀ n : ℕ, ∀ f : ι → Word, (∀ i, (f i).length < n) → M.V.val (sample f) ≤ r from
      h (Finset.univ.sup (fun i => (f i).length) + 1) f
        (fun i => Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (f j).length) (Finset.mem_univ i)))
    intro n
    induction n with
    | zero =>
      intro _ h
      exact (Nat.not_lt_zero _ (h (Classical.arbitrary ι))).elim
    | succ n ih =>
      intro u hu
      by_cases hn : n = 0
      · have h : ∀ i, u i = [] := fun i => List.length_eq_zero_iff.mp (by have := hu i; omega)
        rw [funext h]
        refine (M.V.transport (sample (fun _ : ι => ([] : Word))) (unit 0) ⟨fun _ => (), fun _ _ _ _ => trivial, fun _ => rfl⟩).trans ?_
        rw [M.unit_value, pow_zero]
        exact (le_div_iff₀ hd).2 (by linarith [show 0 < d from M.V.pos digit])
      have t := ih (fun i => (u i).tail) (by
        intro i
        rw [List.length_tail]
        have := hu i
        omega)
      refine (M.peel _).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left t (M.V.pos _).le)).trans ?_)
      have er : r * (1 - d) = 1 := div_mul_cancel₀ _ hd.ne'
      change 1 + d * r ≤ r
      linarith

end Market
end
end Shannon.Seven
