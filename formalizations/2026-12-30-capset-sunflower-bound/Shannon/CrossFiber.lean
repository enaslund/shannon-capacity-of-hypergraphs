module

public import Shannon.CrossUnused

@[expose] public section

/-!
# What the auxiliary ordered coordinate pays on each word
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Cross
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false


open Twin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y z : Word ι}
attribute [local instance high] choiceEq
variable {V : Global cap} {a : Fin 3} {j k n r : ℕ}


variable {A : Rows (Ambient ι j)} {w : Word ι → ℝ}


variable (u : Axial.Contact V)

def pairCost := ![u.x,u.y]

lemma pos (i : Fin 2) : 0 ≤ pairCost u i := by
  fin_cases i
  · exact u.xp.le
  · exact u.yp.le

def fiber (u : Axial.Contact V) (w : Word ι → ℝ) (A : Rows (Ambient ι j)) (x : Word ι) :=
  if idle A x then w x else w x * u.y

omit [DecidableEq ι] in
lemma fiber_pos (hw : ∀ x, 0 ≤ w x) (x : Word ι) : 0 ≤ fiber u w A x := by
  unfold fiber; split
  · exact hw x
  exact mul_nonneg (hw x) u.yp.le

omit [DecidableEq ι] in
lemma fiber_cost (hw : ∀ x, 0 ≤ w x) (x : Word ι) :
    fiber u w A x ≤ cost V (times (words ι) ordered) (tensor w (pairCost u))
      ({x} ×ˢ letters A x) := by
  rw [cost_times V _ _ hw (pos u),singleton_cost V _ hw]
  by_cases h : idle A x
  · rw [letters,ite_eq_left h,cost_univ,show ordered.price V (pairCost u) = 1 from u.unit,mul_one]
    simp [fiber,h]
  rw [letters,ite_eq_right h,singleton_cost V _ (pos u)]
  simp [fiber,h,pairCost]

lemma fibers (hw : ∀ x, 0 ≤ w x) (B : Finset (Word ι)) (d : Word ι → Finset (Fin 2))
    {v : Word ι → ℝ}
    (h : ∀ x, v x ≤ cost V (times (words ι) ordered) (tensor w (pairCost u)) ({x} ×ˢ d x)) :
    cost V (words ι) v B ≤ cost V (times (words ι) ordered) (tensor w (pairCost u))
      (Finset.univ.filter fun z : Word ι × Fin 2 => z.1 ∈ B ∧ z.2 ∈ d z.1) := by
  refine quotient V _ _ (block (words ι) B) (Finset.univ.filter fun z : Word ι × Fin 2 => z.1 ∈ B ∧ z.2 ∈ d z.1)
    (fun x => {x.val} ×ˢ d x.val) _ (fun x => mul_nonneg (hw _) (pos u _)) ?_ ?_
    (fun x => h x.val)
  · intro x y hy
    obtain ⟨e,h⟩ := Finset.mem_product.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [Finset.mem_singleton.mp e]; exact ⟨x.property,h⟩⟩
  intro i j k x y z hx hy hz e
  have p := e.1
  rw [Finset.mem_singleton.mp (Finset.mem_product.mp hx).1,
    Finset.mem_singleton.mp (Finset.mem_product.mp hy).1,
    Finset.mem_singleton.mp (Finset.mem_product.mp hz).1] at p
  exact p

lemma fiber_price (hw : ∀ x, 0 ≤ w x) :
    cost V (words ι) (fiber u w A) (quiet a A) ≤
      cost V (times (words ι) ordered) (tensor w (pairCost u)) (light a A) :=
  fibers u hw _ _ (fiber_cost u hw)

def fee (w : Word ι → ℝ) (A : Rows (Ambient ι j)) (x : Word ι) :=
  if single x then (1-u.x)*w x*ind (delay A x) else 0

def doubled (w : Word ι → ℝ) (a : Fin 3) (A : Rows (Ambient ι j)) :=
  cost V (times (words ι) ordered) (tensor w (pairCost u)) (heavy a A)

lemma doubled_bound {A : Rows (Ambient ι 4)} (hw : ∀ x, 0 ≤ w x) :
    ∑ l : Slot ι, Twin.reward V (shield u w A) a A l.val ≤
    doubled u w a A + ∑ x ∈ byRes single a, (1-u.x)*w x*ind (delay A x) := by
  let B := zone a A 0
  let v (x : Word ι) := if single x ∧ ¬guarded A x then w x else u.x*w x
  have vp (x) : 0 ≤ v x := by
    unfold v
    split
    · exact hw _
    exact mul_nonneg u.xp.le (hw _)
  have fp (x) : 0 ≤ fee u w A x := by
    unfold fee
    split
    · exact mul_nonneg (mul_nonneg (sub_nonneg.mpr u.x_le) (hw x)) (by unfold ind; split <;> norm_num)
    exact le_rfl
  have grant (x) : shield u w A x ≤ v x + fee u w A x := by
    have t := mul_le_of_le_one_left (hw x) u.x_le
    have hp := fp x
    by_cases g : single x ∧ ¬guarded A x
    · rw [show v x = w x from ite_eq_left g,shield]
      split <;> linarith
    simp only [v,g,↓reduceIte,shield]
    split
    · rename_i h
      have p : guarded A x := Classical.byContradiction fun p => g ⟨h.1,p⟩
      have d : delay A x := by
        unfold guarded at p
        unfold delay
        tauto
      simp only [fee,ind,h.1,d,↓reduceIte]
      exact le_of_eq (by ring)
    exact le_add_of_nonneg_right hp
  refine (full_reward V (shield_pos u hw A)).trans ?_
  have add : cost V (words ι) (shield u w A) B ≤
      cost V (words ι) v B + cost V (words ι) (fee u w A) B := by
    cases isEmpty_or_nonempty ↥B
    · simp [cost, Model.price]
    exact (block (words ι) B).combine V (u := fun i => v i.val) (v := fun i => fee u w A i.val)
      (fun i => vp _) (fun i => fp _) (fun i => grant i.val)
  refine add.trans (add_le_add (fibers u hw B (rights A) ?_) ?_)
  · intro x
    rw [cost_times V _ _ hw (pos u),singleton_cost V _ hw]
    by_cases s : single x ∧ ¬guarded A x
    · rw [rights,ite_eq_left s,cost_univ,show ordered.price V (pairCost u) = 1 from u.unit]
      simp [v,s]
    rw [rights,ite_eq_right s,singleton_cost V _ (pos u)]
    simp [v,pairCost,s,mul_comm]
  · have h : B ⊆ Finset.univ.filter (fun x : Word ι => res x = a) :=
      fun _ e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(in_zone e).1⟩
    refine (cost_mono V _ _ h).trans ?_
    refine ((block (words ι) _).upper V (w := fun i => fee u w A i.val) (fun _ => fp _)).trans ?_
    rw [Finset.sum_coe_sort]
    exact le_of_eq (by
      simp only [fee,byRes,Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl)

def binaryPay (w : Word ι → ℝ) (A : Rows (Ambient ι j)) (x : Word ι) :=
  w x - (1-u.y)*w x*ind (shadow (down x).val A (chart j x))

omit [DecidableEq ι] in
lemma binary_eq (p : binary x) : binaryPay u w A x = fiber u w A x := by
  by_cases e : shadow (down x).val A (chart j x) <;>
    simp [binaryPay,fiber,idle,p,e,ind]
  ring

def extraPay (w : Word ι → ℝ) (A : Rows (Ambient ι j)) (x : Word ι) :=
  w x * ind (firm (rank x) A (chart j x))

def sumPay (η κ : ℝ) (w : Word ι → ℝ) (a : Fin 3) (A : Rows (Ambient ι j)) :=
  (∑ x ∈ byRes binary a, binaryPay u w A x) +
    κ*η*u.y*(∑ x ∈ byRes twice a, extraPay w A x)

variable {η κ : ℝ}

lemma sum_eq :
    sumPay u η κ w a A = ∑ x ∈ quiet a A, credit κ η (fiber u w A) x := by
  simp only [sumPay,byRes,quiet,Finset.sum_filter,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases b : binary x
  · have p : ¬twice x := fun e => e.bad b
    by_cases s : res x = a <;> simp [b,p,s,credit,binary_eq u b]
  by_cases t : twice x
  · by_cases s : res x = a <;> by_cases q : firm (rank x) A (chart j x) <;>
      simp [credit,doubleTip,b,t,s,fiber,idle,q,ind,extraPay]
    ring
  simp [b,t,doubleTip]

lemma sum_pos (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hw : ∀ x, 0 ≤ w x) : 0 ≤ sumPay u η κ w a A := by
  rw [sum_eq]
  refine Finset.sum_nonneg fun x _ => ?_
  have h : 0 ≤ fiber u w A x := fiber_pos u hw x
  unfold credit
  split <;> positivity

lemma light_price (hη : 0 ≤ η) (R : RankBound V η) (hκ : 0 ≤ κ) (H : Factor V κ)
    (hw : ∀ x, 0 ≤ w x) :
    sumPay u η κ w a A ≤ cost V (times (words ι) ordered) (tensor w (pairCost u)) (light a A) := by
  rw [sum_eq]
  refine (price hη R hκ H (fiber_pos u hw) (a := a) ?_).trans (fiber_price u hw)
  intro x hx
  obtain ⟨p,q⟩ := in_quiet.mp hx
  exact ⟨q.imp_right And.left,p⟩

def offer (η κ : ℝ) (w : Word ι → ℝ) (a : Fin 3) (A : Rows (Ambient ι j)) : Fin 2 → ℝ :=
  ![doubled u w a A,sumPay u η κ w a A]

lemma offer_pos (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hw : ∀ x, 0 ≤ w x) (i : Fin 2) :
    0 ≤ offer u η κ w a A i := by
  fin_cases i
  · exact cost_nonneg _ _ _ _
  exact sum_pos u hη hκ hw

lemma offer_price (hη : 0 ≤ η) (R : RankBound V η) (hκ : 0 ≤ κ) (H : Factor V κ)
    (hw : ∀ x, 0 ≤ w x) (a : Fin 3) (A : Rows (Ambient ι j)) :
    ordered.price V (offer u η κ w a A) ≤
      cost V (words ι) w (Finset.univ.filter fun x => res x = a) := by
  let g := times (words ι) ordered
  let v := tensor w (pairCost u)
  let b := (Finset.univ.filter fun x : Word ι => res x = a) ×ˢ (Finset.univ : Finset (Fin 2))
  have x : heavy a A ⊆ b := fun m h => Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(in_zone (Finset.mem_filter.mp h).2.1).1⟩,Finset.mem_univ _⟩
  have y : light a A ⊆ b := fun m h => Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(in_quiet.mp (Finset.mem_filter.mp h).2.1).1⟩,Finset.mem_univ _⟩
  have sym : Symm g := by
    have f : ∀ i j k, S2 i j k → S2 j k i ∧ S2 j i k := by unfold S2; decide
    exact ⟨fun e => ⟨rot e.1,(f _ _ _ e.2).1⟩,fun e => ⟨swap e.1,(f _ _ _ e.2).2⟩⟩
  have e := ordered_cost V (fun i => mul_nonneg (hw i.1) (pos u i.2) : ∀ i, 0 ≤ v i) x y sym avoid
  change S V (cost V g v (heavy a A)) (cost V g v (light a A)) ≤
    cost V (times (words ι) ordered) (tensor w (pairCost u))
      ((Finset.univ.filter fun x : Word ι => res x = a) ×ˢ (Finset.univ : Finset (Fin 2))) at e
  rw [cost_times V _ _ hw (pos u) _ Finset.univ,cost_univ,
    show ordered.price V (pairCost u) = 1 from u.unit,mul_one] at e
  refine (ordered.mono V (by intro i; fin_cases i <;> apply cost_nonneg) ?_).trans e
  intro i
  fin_cases i
  · exact le_rfl
  exact light_price u hη R hκ H hw

end Shannon.Layer.Active.Chain.Cross
