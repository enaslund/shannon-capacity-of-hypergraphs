module

public import Shannon.Quotient

@[expose] public section

/-!
# Matching positions after the first labels are known

A letter can be used alone or marked for grouping. For the latter use,
three roles occur at equal frequencies across three rotated copies of
a word type. We can therefore run a joint program on the three letters.

The mark is private bookkeeping. For each word of visible letters we take
the best available program. In the sum, each placement of marks is
charged its probability under independent marking.
-/

namespace Shannon.TernaryCorner
open Finset
noncomputable section
variable {n : ℕ} {G : Game} {I K A : Type} [Fintype I] [Fintype K]

theorem Earns.zero : Earns n G 0 := by
  let p : Program n G := {
    E := Empty
    input := Empty.elim
    lab := fun _ => Empty.elim
    zero := fun _ e => nomatch e
    determine := fun e => nomatch e
    cost := fun _ => Empty.elim
    nn := fun _ e => nomatch e
    cover := fun _ e => nomatch e }
  exact ⟨p,sum_nonneg fun _ _ => p.reward_nn _⟩

theorem Earns.reindex (g : K → Game) (e : I ≃ K) {r : ℝ}
    (h : Earns n (together fun i => g (e i)) r) : Earns n (together g) r := by
  let f (x : ∀ i, (g (e i)).X) : ∀ k, (g k).X :=
    (Equiv.piCongrLeft (fun k => (g k).X) e) x
  have fe (x : ∀ i, (g (e i)).X) (i) : f x (e i) = x i := by simp [f]
  apply h.map (H := together g) f
  · intro a b j t i
    have u : (g (e i)).same (f a (e i)) (f b (e i)) j := t (e i)
    rwa [fe,fe] at u
  · intro x
    exact (Fintype.prod_equiv e (fun i => (g (e i)).weight (x i))
      (fun i => (g i).weight (f x i)) (by simp [fe])).le

theorem Earns.flatten {g : K → I → Game} {r : I → ℝ}
    (hr : ∀ i, 0 ≤ r i) (h : ∀ i, Earns n (together fun k => g k i) (r i)) :
    Earns n (together fun t : K × I => g t.1 t.2) (∏ i, r i) := by
  apply (Earns.parallel hr h).map (H := together fun t : K × I => g t.1 t.2) (fun x t => x t.2 t.1)
  · exact fun _ _ _ t i k => t (k,i)
  · intro x
    change ∏ i, ∏ k, (g k i).weight (x i k) ≤
      ∏ t : K × I, (g t.1 t.2).weight (x t.2 t.1)
    rw [prod_comm, Fintype.prod_prod_type]

/-- A word of visible letters, followed by the best conditional program
at depth n. The fixed prefactor C is immaterial to the final bound. -/
def WordBound (n : ℕ) (g : A → Game) [Fintype A] (C V : ℝ) :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (r : (I → A) → ℝ),
    (∀ w, Earns n (together fun i => g (w i)) (r w)) →
      ∑ w, r w ≤ C * V^Fintype.card I

variable [Fintype A]
namespace WordBound

/-- Cycle three copies, moving only the marks designated for grouping. -/
structure Marking (n : ℕ) (g : A → Game) where
  rot : J → A × Bool → A × Bool
  inj : ∀ k, Function.Injective (rot k)
  prob : A × Bool → ℝ
  nn : ∀ x, 0 ≤ prob x
  total : ∀ a, ∑ b, prob (a,b) = 1
  v : A × Bool → ℝ
  pos : ∀ x, 0 ≤ v x
  packet : ∀ x, ∃ r : ℝ, 0 ≤ r ∧
    Earns n (together fun k => g (rot k x).1) r ∧
    v x ^ 3 ≤ r * ∏ k, prob (rot k x)

variable {g : A → Game} {C V : ℝ} (m : Marking n g)

omit [Fintype A] in
private theorem permute [DecidableEq A] {b : ℕ} {x y : Fin b → A}
    (h : profile x = profile y) : ∃ e : Equiv.Perm (Fin b), ∀ i, y (e i) = x i := by
  let f (a : A) : {i // x i = a} ≃ {i // y i = a} :=
    Fintype.equivOfCardEq (congrArg Fin.val (congrFun h a))
  exact ⟨Equiv.ofFiberEquiv f,Equiv.ofFiberEquiv_map f⟩

private theorem rotate [DecidableEq A] {b : ℕ} {t : A × Bool → Fin (b+1)}
    (a : J → {u : Fin b → A × Bool // profile u = t}) :
    ∃ r : ℝ, 0 ≤ r ∧ Earns n (together fun i : J × Fin b =>
        g (m.rot i.1 ((a i.1).val i.2)).1) r ∧
      (∏ k, ∏ i, m.v ((a k).val i)) ≤
        r * ∏ i : J × Fin b, m.prob (m.rot i.1 ((a i.1).val i.2)) := by
  let x := (a 0).val
  choose e he using fun k => permute ((a 0).property.trans (a k).property.symm)
  choose r hr pr bound using fun i => m.packet (x i)
  let σ := Equiv.prodCongrRight e
  refine ⟨∏ i, r i, prod_nonneg fun i _ => hr i, ?_, ?_⟩
  · apply Earns.reindex _ σ
    change Earns n (together fun i : J × Fin b =>
      g (m.rot i.1 ((a i.1).val (e i.1 i.2))).1) _
    simp_rw [he]
    exact Earns.flatten hr pr
  · rw [← Equiv.prod_comp σ]
    change _ ≤ (∏ i, r i) *
      (∏ i : J × Fin b, m.prob (m.rot i.1 ((a i.1).val (e i.1 i.2))))
    have eq (k : J) : ∏ i, m.v ((a k).val i) = ∏ i, m.v (x i) :=
      profile_prod _ ((a k).property.trans (a 0).property.symm)
    simp_rw [he,eq]
    rw [prod_const,card_univ,show Fintype.card J = 3 from Fintype.card_fin _, ← prod_pow,
      Fintype.prod_prod_type, prod_comm (f := fun k i => m.prob (m.rot k (x i))),
      ← prod_mul_distrib]
    exact prod_le_prod₀ (fun i _ => pow_nonneg (m.pos _) _) (fun i _ => bound i)

private theorem average [Nonempty I] (h : WordBound n g C V) {D : Type} [Fintype D]
    (letter : D → I → A × Bool) (inj : Function.Injective letter)
    (earn : D → ℝ) (he : ∀ a, 0 ≤ earn a)
    (ok : ∀ a, Earns n (together fun i => g (letter a i).1) (earn a)) :
    ∑ a, earn a * ∏ i, m.prob (letter a i) ≤ C * V^Fintype.card I := by
  classical
  let seen (a : D) (i : I) := (letter a i).1
  have best (w : I → A) : ∃ r, 0 ≤ r ∧ Earns n (together fun i => g (w i)) r ∧
      ∀ a, seen a = w → earn a ≤ r := by
    by_cases u : (univ.filter (fun a => seen a = w)).Nonempty
    · obtain ⟨a,ha,l⟩ := exists_max_image _ earn u
      have e := (mem_filter.mp ha).2
      exact ⟨earn a,he a,by rw [← e]; exact ok a,
        fun b p => l b (mem_filter.mpr ⟨mem_univ _,p⟩)⟩
    · exact ⟨0,le_rfl,Earns.zero,fun b p => (u ⟨b,mem_filter.mpr ⟨mem_univ _,p⟩⟩).elim⟩
  choose r hr hab hm using best
  let z (a : D) : (I → A) × (I → Bool) := (seen a, fun i => (letter a i).2)
  have hi : Function.Injective z := by
    intro a b t
    exact inj (funext fun i => Prod.ext (congrFun (congrArg Prod.fst t) i)
      (congrFun (congrArg Prod.snd t) i))
  let f (w : (I → A) × (I → Bool)) := r w.1 * ∏ i, m.prob (w.1 i,w.2 i)
  calc
    _ ≤ ∑ a, f (z a) := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (hm (seen a) a rfl) (prod_nonneg fun _ _ => m.nn _)
    _ ≤ ∑ w, f w := by
      rw [← sum_image hi.injOn]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => mul_nonneg (hr _) (prod_nonneg fun _ _ => m.nn _))
    _ = ∑ w, r w := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro w _
      change ∑ b : I → Bool, r w * ∏ i, m.prob (w i,b i) = r w
      rw [← mul_sum, ← Fintype.prod_sum (fun i b => m.prob (w i,b))]
      simp only [m.total,prod_const_one,mul_one]
    _ ≤ _ := h I r hab

private theorem one_type (h : WordBound n g C V) (hc : 1 ≤ C) (hv : 0 < V)
    [DecidableEq A] {b : ℕ} (hb : 0 < b) (t : A × Bool → Fin (b+1)) :
    ∑ a : {a : Fin b → A × Bool // profile a = t}, ∏ i, m.v (a.val i) ≤ C * V^b := by
  classical
  let : NeZero b := ⟨hb.ne'⟩
  let T := {a : Fin b → A × Bool // profile a = t}
  let letter (a : J → T) (i : J × Fin b) := m.rot i.1 ((a i.1).val i.2)
  have inj : Function.Injective letter := by
    intro a c p
    exact funext fun k => Subtype.ext (funext fun i => m.inj k (congrFun p (k,i)))
  choose r hr hp hw using fun a : J → T => rotate m a
  apply le_of_pow_le_pow_left₀ (show (3 : ℕ) ≠ 0 by decide)
    (mul_nonneg (zero_le_one.trans hc) (by positivity))
  calc
    _ = ∏ _ : J, ∑ a : T, ∏ i, m.v (a.val i) := by simp [J,T]
    _ = ∑ a : J → T, ∏ k, ∏ i, m.v ((a k).val i) :=
      Fintype.prod_sum (fun (_ : J) (a : T) => ∏ i, m.v (a.val i))
    _ ≤ ∑ a, r a * ∏ i, m.prob (letter a i) := sum_le_sum fun a _ => hw a
    _ ≤ C * V ^ Fintype.card (J × Fin b) := average m h letter inj r hr hp
    _ ≤ _ := by
      rw [Fintype.card_prod,show Fintype.card J = 3 from Fintype.card_fin _,Fintype.card_fin,
        Nat.mul_comm 3 b,pow_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by decide)) (by positivity)

theorem total (h : WordBound n g C V) (hc : 1 ≤ C) (hv : 0 < V) :
    ∑ x, m.v x ≤ V := by
  classical
  apply absorb (K := C) (Fintype.card (A × Bool)) hv (zero_le_one.trans hc)
  intro b hb
  calc
    _ = ∏ _ : Fin b, ∑ x, m.v x := by simp
    _ = ∑ a : Fin b → A × Bool, ∏ i, m.v (a i) := Fintype.prod_sum (fun _ => m.v)
    _ = ∑ t : A × Bool → Fin (b+1),
          ∑ a : {a : Fin b → A × Bool // profile a = t}, ∏ i, m.v (a.val i) :=
      (Fintype.sum_fiberwise profile (fun a : Fin b → A × Bool => ∏ i, m.v (a i))).symm
    _ ≤ ∑ _ : A × Bool → Fin (b+1), C * V^b := sum_le_sum fun t _ => one_type m h hc hv hb t
    _ = _ := by simp

end WordBound

/-- How to use a group of three different letters. A fraction α of each
letter is set aside for the joint program. -/
structure Allocation (n : ℕ) (g : J → Game) where
  α : J → ℝ
  frac : ∀ j, 0 ≤ α j ∧ α j ≤ 1
  s : J → ℝ
  solo : ∀ j, Earns n (g j) (s j)
  spos : ∀ j, 0 ≤ s j
  z : ℝ
  joint : Earns n (together g) z
  zpos : 0 ≤ z
  c : ℝ
  cpos : 0 ≤ c
  share : c^3 ≤ z * ∏ j, α j

def Allocation.value {g : J → Game} (a : Allocation n g) :=
  (∑ j, (1 - a.α j) * a.s j) + 3 * a.c

def Priced (n : ℕ) (g : J → Game) (v : ℝ) := ∃ a : Allocation n g, v ≤ a.value

/-- A polynomial minorant of the cube root, tangent at 1. -/
private theorem lower_cube {x y : ℝ} (h : x ≤ y) (hy : 0 ≤ y) :
    (max (x * (5-2*x)/3) 0)^3 ≤ y := by
  rcases le_total (x * (5-2*x)/3) 0 with l|l
  · simpa [max_eq_right l] using hy
  rw [max_eq_left l]
  have hx : 0 ≤ x := by nlinarith [sq_nonneg x]
  have hu : x ≤ 5/2 := by nlinarith
  have hz : 0 ≤ 8*x^3 - 44*x^2 + 54*x + 27 := by
    nlinarith [mul_nonneg hx (sq_nonneg (4*x-11))]
  exact le_trans (by nlinarith only [mul_nonneg (sq_nonneg (x-1)) (mul_nonneg hx hz)] :
    (x * (5-2*x)/3)^3 ≤ x) h

/-- Polynomial form of the bound. Even negative lower estimates for the
individual or joint programs are harmless. -/
def combined (s : J → ℝ) (z t : ℝ) (v : J → ℝ) : ℝ :=
  let q := z * ∏ j, v j
  (∑ j, (1-t*v j) * s j) + t * q * (5-2*q)

theorem Priced.combine {g : J → Game} {s : J → ℝ} {z t : ℝ} {v : J → ℝ}
    (hs : ∀ j, Earns n (g j) (s j)) (hz : Earns n (together g) z)
    (ht : 0 ≤ t) (hv : ∀ j, 0 ≤ v j) (hf : ∀ j, t * v j ≤ 1) :
    Priced n g (combined s z t v) := by
  let q := z * ∏ j, v j
  have pp : 0 ≤ ∏ j, v j := prod_nonneg fun _ _ => hv _
  let a : Allocation n g := {
    α j := t * v j
    frac j := ⟨mul_nonneg ht (hv j),hf j⟩
    s j := max (s j) 0
    solo j := (hs j).nonneg
    spos _ := le_max_right _ _
    z := max z 0
    joint := hz.nonneg
    zpos := le_max_right _ _
    c := t * max (q * (5-2*q)/3) 0
    cpos := mul_nonneg ht (le_max_right _ _)
    share := by
      rw [mul_pow,prod_mul_distrib,prod_const,card_univ,show Fintype.card J = 3 from
        Fintype.card_fin _,mul_left_comm (max z 0)]
      exact mul_le_mul_of_nonneg_left
        (lower_cube (mul_le_mul_of_nonneg_right (le_max_left z 0) pp)
          (mul_nonneg (le_max_right _ _) pp)) (pow_nonneg ht _) }
  refine ⟨a, add_le_add (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (le_max_left (s j) 0) (sub_nonneg.mpr (hf j))) ?_⟩
  change t*q*(5-2*q) ≤ 3 * (t * max (q*(5-2*q)/3) 0)
  linarith [mul_le_mul_of_nonneg_left (le_max_left (q*(5-2*q)/3) (0:ℝ)) ht]

/-- Sum the prices of all groups of letters. -/
theorem WordBound.priced {g : I × J → Game} {v : I → ℝ} {C V : ℝ}
    (h : WordBound n g C V) (hc : 1 ≤ C) (hv : 0 < V)
    (ha : ∀ i, Priced n (fun j => g (i,j)) (v i)) : ∑ i, v i ≤ V := by
  classical
  choose a hval using ha
  let rot (k : J) (x : (I × J) × Bool) : (I × J) × Bool :=
    ((x.1.1,if x.2 then x.1.2+k else x.1.2),x.2)
  let prob (x : (I × J) × Bool) :=
    if x.2 then (a x.1.1).α x.1.2 else 1 - (a x.1.1).α x.1.2
  let val (x : (I × J) × Bool) :=
    if x.2 then (a x.1.1).c else prob x * (a x.1.1).s x.1.2
  have nn (x) : 0 ≤ prob x := by
    unfold prob
    split
    · exact (Allocation.frac _ _).1
    · exact sub_nonneg.mpr (Allocation.frac _ _).2
  let m : WordBound.Marking n g := {
    rot := rot
    inj := fun k => by
      rintro ⟨⟨i,j⟩,b⟩ ⟨⟨u,v⟩,c⟩
      cases b <;> cases c <;> simp [rot]
    prob := prob
    nn := nn
    total := by rintro ⟨i,j⟩; simp [prob]
    v := val
    pos := fun x => by
      unfold val
      split
      · exact Allocation.cpos _
      · exact mul_nonneg (nn x) (Allocation.spos _ _)
    packet := by
      rintro ⟨⟨i,j⟩,b⟩
      cases b with
      | false =>
        refine ⟨∏ _ : J, (a i).s j,prod_nonneg fun _ _ => (a i).spos j,
          Earns.parallel (fun _ => (a i).spos j) (fun _ => (a i).solo j), ?_⟩
        simp only [rot,val,prob,Bool.false_eq_true,ite_false,prod_const,card_univ,
          show Fintype.card J = 3 from Fintype.card_fin _, mul_pow]
        exact le_of_eq (mul_comm _ _)
      | true =>
        refine ⟨(a i).z,(a i).zpos,?_,?_⟩
        · let e : Equiv.Perm J := Equiv.addLeft j
          apply Earns.reindex _ e.symm
          change Earns n (together fun k => g (i,e (e.symm k))) _
          simp only [Equiv.apply_symm_apply]
          exact (a i).joint
        · simp only [rot,val,prob,ite_true]
          rw [show ∏ k, (a i).α (j+k) = ∏ k, (a i).α k from
            Equiv.prod_comp (Equiv.addLeft j) (a i).α]
          exact (a i).share }
  apply le_trans _ (WordBound.total m h hc hv)
  rw [Fintype.sum_prod_type]
  change _ ≤ ∑ x : I × J, ∑ b, val (x,b)
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  apply (hval i).trans
  simp [Allocation.value, val, prob, sum_add_distrib, J, add_comm]

end
end Shannon.TernaryCorner
