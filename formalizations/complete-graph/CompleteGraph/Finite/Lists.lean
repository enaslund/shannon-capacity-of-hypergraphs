module

public import CompleteGraph.Finite.Observation

@[expose] public section

/-!
# Exact list costs under relabeling

Some long questions at sizes ten through twelve use only one direction.
We number it six and retain one high function on the support.
-/

noncomputable section
namespace Shannon.Complete.FiniteColumns
open Trial ListPrice Finset

variable {n : ℕ}

def narrow (u : Painting n) : Prop := ∀ j, u j = 0 ∨ u j = 6
instance (u : Painting n) : Decidable (narrow u) := by unfold narrow; infer_instance

def height (b : Bool) (u : Painting n) := if narrow u then 1 else width b

def cost (t : ℝ) (b : Bool) (u : Painting n) :=
  (height b u:ℝ)*(1-t) + ((active u).card:ℝ)*t

lemma cost_perm (t : ℝ) (b : Bool) (u : Painting n) (σ : Permutation n) :
    cost t b (u ∘ σ) = cost t b u := by
  have e : narrow (u ∘ σ) ↔ narrow u := by
    unfold narrow
    exact (σ.surjective.forall (p := fun i => u i = 0 ∨ u i = 6)).symm
  have j : (active (u ∘ σ)).card = (active u).card := by
    rw [active,active,← Fintype.card_subtype,← Fintype.card_subtype]
    exact Fintype.card_congr (σ.subtypeEquiv fun _ => Iff.rfl)
  simp only [cost,height,e,j]

structure Price where
  val : ℝ
  pos : 0 < val
  small : val ≤ 1

variable (p : Price) (b : Bool) (u : Painting n)

lemma exists_list : ∃ A : ColumnList b u,
    (∀ i, A.price i = p.val) ∧ A.list.cost ≤ cost p.val b u := by
  unfold cost height
  split
  next hu =>
    let v (_ : Fin 1) (x : Fin n) : E := if u x = 0 then 0 else 1
    have off (j x) (hx : x ∉ active u) : v j x = 0 := by
      simp [active] at hx
      simp [v,hx]
    obtain ⟨M,h,l,c⟩ := compress (active u) v off p.pos.le p.small
    have high (w : Vec) : (fun i => w.dot (column b (u i))) ∈ M.space 1 := by
      have e : (fun i => w.dot (column b (u i))) =
          (w.dot (column b 6)) • v 0 := by
        ext i
        rcases hu i with a|a
        · cases b <;> simp [a,v,Vec.dot,column,show E.o = 0 by rfl]
        · simp [a,v]
      rw [e]
      exact (M.space 1).smul_mem _ (h 0)
    exact ⟨⟨M,fun _ => p.val,fun _ => p.pos.le,high,fun i hi => l i (by simp [active,hi])⟩,
      fun _ => rfl,c⟩
  next =>
    exact ⟨standard p.pos.le p.small b u,fun _ => rfl,basis_cost p.pos.le p.small b u⟩

def lists : ColumnList b u := (exists_list p b u).choose

lemma priced (i : Fin n) : (lists p b u).price i = p.val :=
  (exists_list p b u).choose_spec.1 i

lemma affordable : (lists p b u).list.cost ≤ cost p.val b u :=
  (exists_list p b u).choose_spec.2

variable {I S : Type} [Fintype I] [Fintype S] [NeZero n] (L : Model n S)
  (long : S → Bool) (f : I → Lane S) {w : I → ℝ}

def slot (h : Same L f) (hm : Marked L w f) : Slot E n (prob (n:=n) w) (S × Painting n) where
  ask := observe f
  list q := (lists p (long q.1) q.2).list
  D j := L.factor (f j.1).shape (f j.1).mark
  Dpos _ := L.pos _ _
  ref := reference L
  ref_nonneg := reference_nn L
  projection := projection L w f h hm

lemma slot_cost (h : Same L f) (hm : Marked L w f) :
    (slot p L long f h hm).cost ≤ ∑ s, L.weight s * cost p.val (long s) (L.base s) := by
  unfold Slot.cost
  simp only [slot]
  rw [reference_eval]
  refine sum_le_sum fun s _ => ?_
  have lim (σ : Permutation n) : (lists p (long s) (L.base s ∘ σ)).list.cost ≤
      cost p.val (long s) (L.base s) :=
    (affordable _ _ _).trans_eq (cost_perm _ _ _ _)
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun σ _ => lim σ)
    (div_nonneg (L.nn s) (Npos n).le)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  change L.weight s / N n * N n * _ = _
  rw [div_mul_cancel₀ _ (Npos n).ne']

lemma slot_fee (h : Same L f) (hm : Marked L w f) :
    fee (slot p L long f h hm) = ∑ i, w i * Real.log (L.factor (f i).shape (f i).mark) :=
  expectation n w fun i => Real.log (L.factor (f i).shape (f i).mark)

end Shannon.Complete.FiniteColumns
