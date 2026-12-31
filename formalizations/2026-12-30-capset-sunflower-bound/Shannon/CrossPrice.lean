module

public import Shannon.TwinPower
public import Shannon.TritSlope

@[expose] public section

/-!
# A fixed residue with zero or two exceptions

Split off one coordinate containing an exception. The two binary
fibers keep the original problem with fewer words. In the third
fiber each word has just one further exception. Thus a single
application of the slope on the ternary line pays for that fiber.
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


def twice (x : Word ι) :=
  ∃ i h, i ≠ h ∧ ∀ k, x k = 2 ↔ k = i ∨ k = h

omit [Fintype ι] [DecidableEq ι] in
lemma twice.at_tip (p : twice x) {i : ι} (e : x i = 2) :
    ∃ h, i ≠ h ∧ ∀ k, x k = 2 ↔ k = i ∨ k = h := by
  obtain ⟨l,h,n,f⟩ := p
  rcases (f i).mp e with rfl|rfl
  · exact ⟨h,n,f⟩
  · exact ⟨l,Ne.symm n,fun k => (f k).trans or_comm⟩

omit [Fintype ι] [DecidableEq ι] in
lemma twice.bad (p : twice x) : ¬binary x := by
  obtain ⟨l,h,_,f⟩ := p
  exact fun e => e l ((f l).mpr (.inl rfl))

variable {s : Finset (Word ι)} {w : Word ι → ℝ} {η κ : ℝ}

lemma tip_value (hη : 0 ≤ η) (R : RankBound V η)
    (hw : ∀ i, 0 ≤ w i) (i : ι) (h : ∀ x ∈ s, twice x ∧ x i = 2 ∧ res x = a) :
    η * ∑ x ∈ s, w x ≤ cost V (words ι) w s := by
  let f (x : Word ι) : Word ι := fun j => if j=i then 0 else x j
  have one {x} (hx : x ∈ s) : single (f x) := by
    obtain ⟨b,n,e⟩ := (h x hx).1.at_tip (h x hx).2.1
    refine ⟨b,fun j => ?_⟩
    by_cases p : j=i
    · simp [f,p,n]
    simp [f,p,e]
  have step {x} (hx : x ∈ s) : res (f x) + 2 = a := by
    rw [← (h x hx).2.2]
    unfold res
    rw [← Finset.add_sum_erase _ (f x) (Finset.mem_univ i),
        ← Finset.add_sum_erase _ x (Finset.mem_univ i), (h x hx).2.1,
        show f x i = 0 by simp [f],zero_add,add_comm]
    exact congrArg (2 + ·) (Finset.sum_congr rfl fun t ht =>
      by simp [f,(Finset.mem_erase.mp ht).1])
  have line {x y z : Word ι} (e : (words ι).H x y z) : (words ι).H (f x) (f y) (f z) := by
    intro j
    by_cases p : j=i
    · simpa [p,f] using C3_diag 0
    simpa [f,p] using e j
  let d (x : Word ι) : Fin (Fintype.card ι + 1) :=
    ⟨(ones (f x)).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  let t k := s.filter fun x => d x = k
  let v k := η * ∑ x ∈ t k, w x
  have eq : ∑ k, v k = η * ∑ x ∈ s, w x := by
    unfold v t
    rw [← Finset.mul_sum,Finset.sum_fiberwise]
  rw [← eq,← independent_price V v (fun k => mul_nonneg hη (Finset.sum_nonneg fun _ _ => hw _))]
  apply quotient V _ _ _ s t _ hw (fun _ => Finset.filter_subset _ _)
  · intro l k m x y z hx hy hz e
    obtain ⟨p,rfl⟩ := Finset.mem_filter.mp hx
    obtain ⟨q,rfl⟩ := Finset.mem_filter.mp hy
    obtain ⟨r,rfl⟩ := Finset.mem_filter.mp hz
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
  by_cases p : j=i
  · rw [p,(h _ (mem x)).2.1,(h _ (mem y)).2.1]
  simpa [f,p] using congrFun e j

def Factor (V : Global cap) (κ : ℝ) : Prop :=
  ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+κ*z ≤ K V x y z

def credit (κ η : ℝ) (w : Word ι → ℝ) (x : Word ι) :=
  if binary x then w x else κ*(η*w x)

set_option maxHeartbeats 550000 in
theorem price (hη : 0 ≤ η) (R : RankBound V η) (hκ : 0 ≤ κ) (H : Factor V κ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ x ∈ s, (binary x ∨ twice x) ∧ res x = a) :
    (∑ x ∈ s, credit κ η w x) ≤ cost V (words ι) w s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  by_cases b : ∀ x ∈ s, binary x
  · rw [Finset.sum_congr rfl (f := credit κ η w) (g := w) (fun x hx => by simp [credit,b x hx]),← Finset.sum_coe_sort]
    apply Layer.free V (block (words ι) _) (fun x => w x.val) (fun _ => hw _)
    intro x y z e
    obtain ⟨p,q⟩ := binary_diag (b _ x.property) (b _ y.property) (b _ z.property) e
    exact ⟨Subtype.ext p,Subtype.ext q⟩
  push Not at b
  obtain ⟨x,hx,m⟩ := b
  obtain ⟨i,u,_,e⟩ := (h _ hx).1.resolve_left m
  have xi := (e i).mpr (.inl rfl)
  let t (d : Fin 3) := s.filter fun y => y i = d
  let v (d : Fin 3) := cost V (words ι) w (t d)
  have p {d : Fin 3} (nd : d ≠ 2) : (∑ y ∈ t d, credit κ η w y) ≤ v d :=
    ih _ ⟨Finset.filter_subset _ _,fun g => nd ((Finset.mem_filter.mp (g hx)).2.symm.trans xi)⟩
      (fun y hy => h y (Finset.mem_filter.mp hy).1)
  have z {y : Word ι} (hy : y ∈ t 2) : twice y ∧ y i = 2 ∧ res y = a := by
    obtain ⟨g,f⟩ := Finset.mem_filter.mp hy
    exact ⟨(h y g).1.resolve_left (fun m => m i f),f,(h y g).2⟩
  have l : (∑ y ∈ t 2, credit κ η w y) ≤ κ*v 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (tip_value hη R hw i (fun _ hy => z hy)) hκ)
    rw [Finset.mul_sum,Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun _ hy => by simp [credit,(z hy).1.bad])
  have sum : (∑ d, ∑ y ∈ t d, credit κ η w y) = ∑ y ∈ s, credit κ η w y :=
    by unfold t; rw [Finset.sum_fiberwise]
  rw [← sum,Fin.sum_univ_three]
  have m : K V (v 0) (v 1) (v 2) ≤ cost V (words ι) w s := by
    rw [show K V (v 0) (v 1) (v 2) = ternary.price V v by
      unfold K; congr 1; funext j; fin_cases j <;> rfl]
    refine quotient V _ _ _ _ t _ hw (fun _ => Finset.filter_subset _ _) ?_ (fun _ => le_rfl)
    intro a b c x y z hx hy hz e
    rw [←(Finset.mem_filter.mp hx).2,←(Finset.mem_filter.mp hy).2,←(Finset.mem_filter.mp hz).2]
    exact e i
  exact (add_le_add (add_le_add (p (by decide)) (p (by decide))) l).trans
    ((H _ _ _ (cost_nonneg _ _ _ _) (cost_nonneg _ _ _ _) (cost_nonneg _ _ _ _)).trans m)

end Shannon.Layer.Active.Chain.Cross
