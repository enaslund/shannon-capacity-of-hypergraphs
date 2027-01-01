module

public import Shannon.ReturnFour
public import Shannon.TritSlope

@[expose] public section

/-!
# Words with zero or two exceptional letters

Split off a coordinate containing a 2. Two of the three blocks
give smaller instances of the same problem. Words in the third
block have just one further 2, so we can use the slope of the
ternary line. Finally sum over the possible pairs of coordinates.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Cross
open Tensor Target Flags Axial
open scoped Classical BigOperators

open Twin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x : Word ι}
attribute [local instance high] choiceEq
variable {V : Global cap} {a : Fin 3}

def twice (x : Word ι) :=
  ∃ i h, i ≠ h ∧ ∀ k, x k = 2 ↔ k = i ∨ k = h

omit [Fintype ι] [DecidableEq ι] in
lemma twice.at_tip (p : twice x) {i : ι} (e : x i = 2) :
    ∃ h, i ≠ h ∧ ∀ k, x k = 2 ↔ k = i ∨ k = h := by
  obtain ⟨l, h, n, f⟩ := p
  rcases (f i).mp e with rfl | rfl
  · exact ⟨h, n, f⟩
  · exact ⟨l, Ne.symm n, fun k => (f k).trans or_comm⟩

omit [Fintype ι] [DecidableEq ι] in
lemma twice.bad (p : twice x) : ¬binary x := by
  obtain ⟨l, h, _, f⟩ := p
  exact fun e => e l ((f l).mpr (.inl rfl))

variable {s : Finset (Word ι)} {w : Word ι → ℝ} {η κ : ℝ}

lemma tip_value (hη : 0 ≤ η) (R : RankBound V η)
    (hw : ∀ i, 0 ≤ w i) (i : ι) (h : ∀ x ∈ s, twice x ∧ x i = 2 ∧ res x = a) :
    η * ∑ x ∈ s, w x ≤ cost V (words ι) w s := by
  let f (x : Word ι) : Word ι := fun j => if j = i then 0 else x j
  have one {x} (hx : x ∈ s) : single (f x) := by
    obtain ⟨b, n, e⟩ := (h x hx).1.at_tip (h x hx).2.1
    refine ⟨b, fun j => ?_⟩
    by_cases p : j = i
    · simp [f, p, n]
    simp [f, p, e]
  have step {x} (hx : x ∈ s) : res (f x) + 2 = a := by
    rw [← (h x hx).2.2]
    have r := res_sub (x := f x) (y := x) {i} fun j hj => by
      simp [f, show j ≠ i by simpa using hj]
    simpa [f, (h x hx).2.1] using sub_eq_sub_iff_add_eq_add.mp r
  have line {x y z : Word ι} (e : (words ι).H x y z) : (words ι).H (f x) (f y) (f z) := by
    intro j
    by_cases p : j = i
    · simpa [p, f] using C3_diag 0
    simpa [f, p] using e j
  let d (x : Word ι) : Fin (Fintype.card ι + 1) :=
    ⟨(ones (f x)).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  let t k := s.filter fun x => d x = k
  let v k := η * ∑ x ∈ t k, w x
  have eq : ∑ k, v k = η * ∑ x ∈ s, w x := by
    unfold v t
    rw [← Finset.mul_sum, Finset.sum_fiberwise]
  rw [← eq, ← independent_price V v (fun k => mul_nonneg hη (Finset.sum_nonneg fun _ _ => hw _))]
  apply quotient V _ _ _ s t _ hw (fun _ => Finset.filter_subset _ _)
  · intro l k m x y z hx hy hz e
    obtain ⟨p, rfl⟩ := Finset.mem_filter.mp hx
    obtain ⟨q, rfl⟩ := Finset.mem_filter.mp hy
    obtain ⟨r, rfl⟩ := Finset.mem_filter.mp hz
    exact ⟨Fin.ext (ranks_equal (one p) (one q) (one r) (line e)
      (add_right_cancel ((step p).trans (step q).symm))),
      Fin.ext (ranks_equal (one q) (one r) (one p) (line (rot e))
        (add_right_cancel ((step q).trans (step r).symm)))⟩
  intro k
  have mem (x : t k) := (Finset.mem_filter.mp x.property).1
  choose p hp using (fun x : t k => one (mem x))
  unfold v
  rw [← Finset.sum_coe_sort]
  refine R (block (words ι) (t k)) _ (fun x => hw x.val)
    (fun x => f x.val) p k.val ?_ hp
    (fun x => congrArg Fin.val (Finset.mem_filter.mp x.property).2) (fun _ _ _ e => line e)
  intro x y e
  apply Subtype.ext
  funext j
  by_cases p : j = i
  · rw [p, (h _ (mem x)).2.1, (h _ (mem y)).2.1]
  simpa [f, p] using congrFun e j

def Factor (V : Global cap) (κ : ℝ) : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + κ * z ≤ K V x y z

def credit (κ η : ℝ) (w : Word ι → ℝ) (x : Word ι) :=
  if binary x then w x else κ * (η * w x)

theorem price (hη : 0 ≤ η) (R : RankBound V η) (hκ : 0 ≤ κ) (H : Factor V κ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ x ∈ s, (binary x ∨ twice x) ∧ res x = a) :
    (∑ x ∈ s, credit κ η w x) ≤ cost V (words ι) w s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  by_cases b : ∀ x ∈ s, binary x
  · rw [Finset.sum_congr rfl (f := credit κ η w) (g := w) (fun x hx => by simp [credit, b x hx]),
      ← Finset.sum_coe_sort]
    apply Layer.free V (block (words ι) _) (fun x => w x.val) (fun _ => hw _)
    intro x y z e
    obtain ⟨p, q⟩ := binary_diag (b _ x.property) (b _ y.property) (b _ z.property) e
    exact ⟨Subtype.ext p, Subtype.ext q⟩
  push Not at b
  obtain ⟨x, hx, m⟩ := b
  obtain ⟨i, u, _, e⟩ := (h _ hx).1.resolve_left m
  have xi := (e i).mpr (.inl rfl)
  let t (d : Fin 3) := s.filter fun y => y i = d
  let v (d : Fin 3) := cost V (words ι) w (t d)
  have p {d : Fin 3} (nd : d ≠ 2) : (∑ y ∈ t d, credit κ η w y) ≤ v d :=
    ih _ ⟨Finset.filter_subset _ _, fun g => nd ((Finset.mem_filter.mp (g hx)).2.symm.trans xi)⟩
      (fun y hy => h y (Finset.mem_filter.mp hy).1)
  have z {y : Word ι} (hy : y ∈ t 2) : twice y ∧ y i = 2 ∧ res y = a := by
    obtain ⟨g, f⟩ := Finset.mem_filter.mp hy
    exact ⟨(h y g).1.resolve_left (fun m => m i f), f, (h y g).2⟩
  have l : (∑ y ∈ t 2, credit κ η w y) ≤ κ * v 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tip_value hη R hw i (fun _ hy => z hy)) hκ)
    rw [Finset.mul_sum, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun _ hy => by simp [credit, (z hy).1.bad])
  have sum : (∑ d, ∑ y ∈ t d, credit κ η w y) = ∑ y ∈ s, credit κ η w y :=
    by unfold t; rw [Finset.sum_fiberwise]
  rw [← sum, Fin.sum_univ_three]
  have m : K V (v 0) (v 1) (v 2) ≤ cost V (words ι) w s := by
    rw [show K V (v 0) (v 1) (v 2) = ternary.price V v by
      unfold K; congr 1; funext j; fin_cases j <;> rfl]
    refine quotient V _ _ _ _ t _ hw (fun _ => Finset.filter_subset _ _) ?_ (fun _ => le_rfl)
    intro a b c x y z hx hy hz e
    rw [←(Finset.mem_filter.mp hx).2, ←(Finset.mem_filter.mp hy).2, ←(Finset.mem_filter.mp hz).2]
    exact e i
  exact (add_le_add (add_le_add (p (by decide)) (p (by decide))) l).trans
    ((H _ _ _ (cost_nonneg _ _ _ _) (cost_nonneg _ _ _ _) (cost_nonneg _ _ _ _)).trans m)

/-! ## The total mass of words with two exceptional coordinates -/

variable {n : ℕ}

lemma twice_cons {x : Word (Fin n)} {i : Fin 3} :
    twice (Fin.cons i x) ↔ (i = 2 ∧ single x) ∨ (i ≠ 2 ∧ twice x) := by
  constructor
  · intro h
    by_cases p : i = 2
    · obtain ⟨k, e, f⟩ := h.at_tip (i := (0 : Fin (n + 1))) (by simpa using p)
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm e)
      exact .inl ⟨p, k, fun l => by simpa using f l.succ⟩
    obtain ⟨k, l, e, f⟩ := h
    have b := not_congr (f 0)
    simp [p] at b
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm b.1)
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm b.2)
    exact .inr ⟨p, k, l, by simpa using e, fun j => by simpa using f j.succ⟩
  rintro (⟨rfl, t, f⟩ | ⟨p, k, l, e, f⟩)
  · refine ⟨0, t.succ, (Fin.succ_ne_zero _).symm, ?_⟩
    intro j; cases j using Fin.cases <;> simp [f]
  refine ⟨k.succ, l.succ, by simpa using e, ?_⟩
  intro j
  cases j using Fin.cases <;> simp [p, f]
  exact ⟨(Fin.succ_ne_zero _).symm, (Fin.succ_ne_zero _).symm⟩

lemma twice_mass (n : ℕ) (t : ℝ) :
    (∑ x ∈ Finset.univ.filter twice, mass (fun _ : Fin (n + 1) => t) x) =
      n * (n + 1 : ℝ) / 2 * t ^ 2 := by
  have h (n : ℕ) (p : Word (Fin n) → Prop) :
      (∑ x ∈ Finset.univ.filter p, mass (fun _ : Fin n => t) x) =
      piece (fun _ : Fin n => t) p (fun _ => 1) := by simp [piece]
  rw [h]
  induction n with
  | zero =>
    have no (x : Word (Fin 1)) : ¬twice x := by
      rintro ⟨i, j, e, _⟩
      exact e (Subsingleton.elim _ _)
    simp [piece, no]
  | succ n ih =>
    have s := tip_mass (fun _ : Fin (n + 1) => t) (fun _ => 1)
    rw [bin.const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    have eq (i : Fin 3) : (fun x : Word (Fin (n + 1)) => twice (Fin.cons i x)) = fun x =>
        (i = 2 ∧ single x) ∨ (i ≠ 2 ∧ twice x) := funext fun _ => propext twice_cons
    rw [cons_sum, Fin.sum_univ_three]
    norm_num [eq, digit, ih, s]
    ring

end Shannon.Layer.Active.Chain.Cross
