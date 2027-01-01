module

public import Shannon.Weights
public import Shannon.Endpoint

@[expose] public section

/-!
# Three alphabets, one valuation

Write S, A and K for the values of the ordered binary alphabet S₂,
the signed alphabet A₂ and the ternary line C₃. Their arguments are
letter weights in order, starting with letter 0. In the capset proof
K(1,1,1) = Θ(C₃). Grouping 0 and 1 gives S(2,1) ≤ Θ(C₃) in `two`.
-/

noncomputable section
namespace Shannon.Target

open Tensor Six Set

def ordered : Model (Fin 2) := ⟨S2, by unfold S2; decide⟩
def signed : Model (Fin 3) := ⟨Ak 2, Ak_diag 2⟩
def ternary : Model (Fin 3) := ⟨C3, C3_diag⟩

def cap : Graph := ternary.graph ![1, 1, 1] ⟨0, by norm_num⟩

variable {T : Graph} (V : Global T)

def S (a b : ℝ) := ordered.price V ![a, b]
def A (a b c : ℝ) := signed.price V ![a, b, c]
def K (a b c : ℝ) := ternary.price V ![a, b, c]

theorem exact_cap (V : Global cap) : V.val cap = capacity C3 := by
  apply V.exact_unweighted
  intro i
  fin_cases i <;> simp [cap, Model.graph]

/-- The unweighted ternary line is the target for the capset argument. -/
lemma K_unit (V : Global cap) : K V 1 1 1 = capacity C3 :=
  (ternary.eq V ⟨0, one_pos⟩).trans (exact_cap V)

theorem ordered_value (a b : ℝ) (hb : 0 < b) : S V a b = Binary.S V a b := by
  rw [S, ordered.eq V ⟨1, hb⟩]
  apply Binary.value V hb
  have he : (fun i : Fin 2 => (![a, b] i).toNNReal) =
      (fun i : Fin 2 => if i = 0 then a.toNNReal else b.toNNReal) := by
    funext i
    fin_cases i <;> rfl
  simp [Model.graph, Weighted.sun, ordered, he]

theorem section_one : (fun a => S V a 1) = Binary.s V := by
  funext a
  rw [ordered_value V _ _ zero_lt_one, Binary.section_one]

private lemma pos₃ {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∀ i : Fin 3, 0 ≤ ![a, b, c] i := by
  intro i
  fin_cases i <;> assumption

lemma S_scale (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    S V a b = b * S V (a / b) 1 := by
  rw [ordered_value V _ _ hb, Binary.homogeneity V ha hb, ordered_value V _ _ zero_lt_one]

lemma A_swap (a b c : ℝ) : A V a b c = A V a c b := by
  have h (x y : ℝ) : A V a x y ≤ A V a y x :=
    signed.relabel V ![0, 2, 1] (by simp only [signed, Ak]; decide)
      (by intro i; fin_cases i <;> rfl)
  exact (h b c).antisymm (h c b)

lemma K_swap (a b c : ℝ) : K V a b c = K V b a c := by
  have h (x y : ℝ) : K V x y c ≤ K V y x c :=
    ternary.relabel V ![1, 0, 2] (by simp only [ternary, C3]; decide)
      (by intro i; fin_cases i <;> rfl)
  exact (h a b).antisymm (h b a)

lemma K_rotate (a b c : ℝ) : K V b c a = K V a b c := by
  have h (x y z : ℝ) : K V y z x ≤ K V x y z :=
    ternary.relabel V ![1, 2, 0] (by simp only [ternary, C3]; decide)
      (by intro i; fin_cases i <;> rfl)
  exact (h a b c).antisymm ((h c a b).trans (h b c a))

lemma K_swap_last (a b c : ℝ) : K V a b c = K V a c b := by
  rw [← K_rotate V a b c, K_swap V b c, K_rotate V a c b]

/-- Average a ternary line with its reflection to equalize two weights. -/
lemma K_balance {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    K V ((a + b) / 2) ((a + b) / 2) c ≤ K V a b c := by
  have h : K V ((a + b) / 2) ((a + b) / 2) c ≤ 1 / 2 * K V a b c + 1 / 2 * K V b a c := by
    apply ternary.mix V (pos₃ ha hb hc) (pos₃ hb ha hc) (by norm_num) (by norm_num)
    intro i
    fin_cases i <;> simp <;> linarith
  rw [K_swap V b a] at h
  linarith only [h]

lemma A_mono (a b c d e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : b ≤ d) (he : c ≤ e) : A V a b c ≤ A V a d e := by
  apply signed.mono V (pos₃ ha (hb.trans hd) (hc.trans he))
  intro i
  fin_cases i
  · exact le_rfl
  · exact hd
  · exact he

lemma A_mix (a b c d e r t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hr : 0 ≤ r) (ht : 0 ≤ t) (h : r + t = 1) :
    A V a (r * b + t * d) (r * c + t * e) ≤ r * A V a b c + t * A V a d e := by
  apply signed.mix V (pos₃ ha hb hc) (pos₃ ha hd he) hr ht
  intro i
  fin_cases i
  · change a ≤ r * a + t * a
    rw [← add_mul, h, one_mul]
  · exact le_rfl
  · exact le_rfl

lemma K_upper (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    K V a b c ≤ a + b + c := by
  refine (ternary.upper V (pos₃ ha hb hc)).trans ?_
  simp [Fin.sum_univ_succ, add_assoc]

lemma K_lower (a b : ℝ) (ha : 0 ≤ a) : 2 * a ≤ K V a a b := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact ternary.nonneg V _
  let G := ternary.graph ![a, a, b] ⟨0, h⟩
  let w (i : Fin 2) (_ : Fin 1) : Fin 3 := ![0, 1] i
  have hw : IsCode G.val.H w := by
    change IsCode C3 w
    unfold w IsCode C3
    decide
  have hbound := V.code_bound G (by decide : 0 < 1) w hw
  rw [K, ternary.eq V ⟨0, h⟩]
  simpa [G, Model.graph, w, Fin.sum_univ_two, max_eq_left ha, two_mul] using hbound

private def unitAtom := Signed.atom 1 (by norm_num)
private def twoAtoms := Signed.pair false unitAtom unitAtom

private lemma unit_price : V.val unitAtom = 1 := by
  simp [unitAtom, V.atom_value]

/-- Use the two independent letters 0 and 1 for the first block.
A zero-sum triple cannot contain exactly two copies of 2. -/
private def reading : Weighted.Reading (Signed.pair true twoAtoms unitAtom).val cap.val where
  word := fun
    | .inl (.inl _) => (0 : Fin 3)
    | .inl (.inr _) => (1 : Fin 3)
    | .inr _ => (2 : Fin 3)
  projects := by
    rintro ((_ | _) | _) ((_ | _) | _) ((_ | _) | _) <;>
      simp [twoAtoms, unitAtom, Signed.pair, Signed.atom, Weighted.pair, Weighted.atom,
        cap, Model.graph, ternary, C3]
  weights := by
    rintro ((_ | _) | _) <;>
      simp [twoAtoms, unitAtom, Signed.pair, Signed.atom, Weighted.pair, Weighted.atom,
        cap, Model.graph, ternary]

/-- Grouping the letters of C₃ into {0, 1} and {2} gives an ordered
binary comparison of weights 2 and 1. -/
lemma two (V : Global cap) : S V 2 1 ≤ capacity C3 := by
  have X : V.val twoAtoms = 2 := by
    rw [V.additive unitAtom unitAtom _ rfl, unit_price]
    norm_num
  have h := V.sun_pair (X := twoAtoms) (Y := unitAtom) (a := 2) (b := 1)
    (ha := by norm_num) (by rw [X]; norm_num) (by rw [unit_price]; norm_num)
  have he := Binary.value V (a := 2) (b := 1) (g := Signed.sun 2 1 (by norm_num))
    zero_lt_one (by simp [Signed.sun])
  rw [ordered_value V _ _ zero_lt_one, ← he, ← exact_cap V]
  exact h.trans (V.transport _ _ reading)

private def copies : Projection twoAtoms.val
    (signed.graph ![1, 1, 1] ⟨0, by norm_num⟩).val (fun _ => unitAtom.val) where
  map := fun (i : Fin 3) _ => if i = 0 then Sum.inl () else Sum.inr ()
  projects i j k _ _ _ := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [twoAtoms, unitAtom, Signed.pair, Signed.atom, Weighted.pair, Weighted.atom,
        signed, Model.graph, Ak]
  within _ _ _ _ _ := trivial
  weights i _ := by fin_cases i <;> rfl

lemma A_total : A V 1 1 1 ≤ 2 := by
  have h := V.quotient twoAtoms (signed.graph ![1, 1, 1] ⟨0, by norm_num⟩)
    (fun _ => unitAtom) copies (by
      intro i
      rw [unit_price]
      change ((![1, 1, 1] i : ℝ).toNNReal : ℝ) ≤ 1
      fin_cases i <;> norm_num)
  rw [V.additive unitAtom unitAtom twoAtoms rfl, unit_price] at h
  rw [A, signed.eq V ⟨0, by norm_num⟩]
  norm_num at h
  exact h

lemma A_eq {a b c : ℝ} (ha : 0 < a) :
    A V a b c = V.val (Signed.signed a.toNNReal b.toNNReal c.toNNReal
      (Real.toNNReal_pos.mpr ha)) := by
  rw [A, signed.eq V ⟨0, ha⟩]
  congr 1
  apply Subtype.ext
  have h : (fun i : Fin 3 => (![a, b, c] i).toNNReal) =
      (fun i : Fin 3 => if i = 0 then a.toNNReal else
        if i = 1 then b.toNNReal else c.toNNReal) := by
    funext i
    fin_cases i <;> rfl
  simp [Signed.signed, Weighted.signed, Model.graph, signed, h]

lemma step (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    A V a (S V t (1 + a * t)) (S V t 1) ≤ S V t 1 * A V a 1 1 := by
  have e : 0 < (1 + a * t) := by positivity
  have h := V.signed_step t.toNNReal a.toNNReal 1 1 (Real.toNNReal_pos.mpr ht)
    (Real.toNNReal_pos.mpr ha) (by norm_num) (by norm_num)
  have left := Binary.value V (a := t) (b := 1 + a * t) e
    (g := Signed.sun (t.toNNReal * 1) (t.toNNReal * a.toNNReal + 1)
      (by simp [Real.toNNReal_pos, ht]))
    (by rw [Real.toNNReal_add (by norm_num : (0 : ℝ) ≤ 1) (mul_pos ha ht).le,
      Real.toNNReal_mul ha.le]; simp [Signed.sun, add_comm, mul_comm])
  have right := Binary.value V (a := t) (b := 1) zero_lt_one
    (g := Signed.sun t.toNNReal 1 (Real.toNNReal_pos.mpr ht)) (by simp [Signed.sun])
  rw [A_eq V ha, A_eq V ha, ordered_value V _ _ e, ordered_value V _ _ zero_lt_one, ← left, ← right]
  simpa only [mul_one, Real.toNNReal_one] using h

/-- The required endpoint laws are consequences of the simultaneous
valuation, with no hypothesis about the capset construction. -/
theorem endpointLaws : EndpointLaws (S V) (A V) where
  sun_unit t _ := ordered.lower V ![t, 1] 1
  sun_single a _ := ordered.lower V ![a, 0] 0
  sun_total := by
    apply (ordered.upper V (w := ![1, 1]) (by intro i; fin_cases i <;> norm_num)).trans
    norm_num [Fin.sum_univ_two]
  sun_scale := S_scale V
  signed_unit a _ := signed.lower V ![a, 1, 1] 1
  signed_single a _ := signed.lower V ![a, 0, 0] 0
  signed_total := A_total V
  signed_scale a b _ hb := by
    rw [A, A, ← signed.scale V _ hb.le]
    apply congrArg (signed.price V)
    funext i
    fin_cases i <;> simp [mul_div_cancel₀ _ hb.ne']
  signed_convex := by
    refine ⟨convex_Ici _, ?_⟩
    intro a ha b hb r t hr ht h
    simp only [smul_eq_mul]
    apply signed.mix V (pos₃ ha zero_le_one zero_le_one) (pos₃ hb zero_le_one zero_le_one) hr ht
    intro i
    fin_cases i <;> simp [h]
  signed_mono a b c ha hb he := A_mono V a b b c c ha hb hb he he
  average a b c ha hb hc := by
    have h := A_mix V a b c c b (1 / 2) (1 / 2) ha hb hc hc hb
      (by norm_num) (by norm_num) (by norm_num)
    rw [A_swap V a c b, show 1 / 2 * b + 1 / 2 * c = (b + c) / 2 by ring,
      show 1 / 2 * c + 1 / 2 * b = (b + c) / 2 by ring] at h
    linarith
  quotient := step V

end Shannon.Target
end

/-!
## Identifying the two nonzero letters in the signed model

When the letters have the same weight, map both to a single atom.
Every triple of nonzero letters is weak, so this is a valid reading.
-/

namespace Shannon.Layer
open Tensor Target
variable {T : Graph} (V : Global T)

lemma pair_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : A V x y y ≤ x + y := by
  let B := Binary.atom x hx
  let D := Binary.atom y hy
  let f : Fin 3 → Unit ⊕ Unit := ![.inl (), .inr (), .inr ()]
  rw [A, Target.signed.eq V ⟨0, hx⟩]
  have he : V.val (Binary.union B D) = x + y := by
    rw [V.additive B D _ rfl, Binary.atom_price, Binary.atom_price]
  rw [← he]
  refine V.transport _ _ ⟨f, ?_, ?_⟩
  · intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [B, D, f, Binary.atom, Binary.union, Weighted.pair, Weighted.atom,
        Model.graph, Target.signed, Ak]
  · intro i
    change Fin 3 at i
    fin_cases i <;> rfl

end Shannon.Layer
