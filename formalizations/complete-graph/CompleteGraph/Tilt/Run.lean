module

public import CompleteGraph.Tilt.Inserts

@[expose] public section

/-!
# Product certificates

The geometry and instruction streams come from the original product
proofs. Each product here is repriced with the weighted ordinary site,
the normalized shell and the four insertion prices. Every local
account must still balance exactly.
-/

namespace Shannon.Complete.Tilt
open Tensor Target Flower Flower.Wide Flower.Stream

open Flower.Wide.Product Flower.Wide.Parity Region Adm.Partition

def Proved (b : Book) (w : Bill) := ∀ M : Frame b, M.level = 0 → w.Sound M.delta 0

lemma Proved.plus {b : Book} {u v : Bill} (hu : Proved b u) (hv : Proved b v) :
    Proved b (u.add v) := fun M e => ((hu M e).add (hv M e)).mono (add_zero _).le

lemma Proved.freeze {b : Book} {u : Bill} {t : Data} (h : Proved b u)
    (test : agrees u t = true) : Proved b (asBill t) := agrees_eq test ▸ h

theorem list_ok {α : Type} (price : Book → α → Quote) (b : Book)
    (good : ∀ (M : Frame b) a, M.L (price b a) 1)
    (l : List (ℕ × ℕ × α)) : Proved b (batch price b l) := by
  induction l with
  | nil => exact fun _ _ => Bill.sound_zero
  | cons v l ih =>
    obtain ⟨n,t,a⟩ := v
    exact Proved.plus (fun M _ => (good M a).pay n t le_rfl) ih

variable {b : Book} {p : Plan} {M : Frame b} {q : Shape}

private noncomputable def initial (D : Space q) (n : ℕ) : Host Word :=
  ⟨fun x y z => ∀ i < n, relation (q i) (x i) (y i) (z i),
    fun x => ∏ i ∈ Finset.range n, D.mass i (x i)⟩

private theorem upper {D : Space q} {u : ℕ → ℝ}
    (cost : ∀ i < D.size, Costs M.V (⟨relation (q i),D.mass i⟩ : Host (Fin 4)) (u i))
    (a : Family) (h : (a.info q).live < 2^D.size)
    (x : ℝ) (e : Can M.V D.host a.Has x) : x ≤ ∏ i ∈ Finset.range D.size, u i := by
  have pr (n) (hn : n ≤ D.size) : Costs M.V (initial D n) (∏ i ∈ Finset.range n, u i) := by
    induction n with
    | zero =>
      exact ⟨Binary.atom 1 one_pos,by simp [Binary.atom_price],
        fun _ => (),fun _ _ _ _ _ h => False.elim (Nat.not_lt_zero _ h),
        fun _ => by simp [initial,Binary.atom,Weighted.atom]⟩
    | succ n ih =>
      rw [Finset.prod_range_succ]
      refine ((ih (by omega)).cross (cost n hn)).map (fun y => (y,y n)) ?_ ?_
      · intro x y z k i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact k.1 i hi
        · exact k.2
      · intro y
        exact (Finset.prod_range_succ (fun i => D.mass i (y i)) n).symm
  obtain ⟨G,hG,f,r,w⟩ := pr D.size le_rfl
  refine (e.bound G f ?_ (fun _ _ => w _)).trans hG
  intro x y z hx hy hz g i
  by_cases hi : i < D.size
  · exact r _ _ _ g i hi
  have hi' := Nat.testBit_eq_false_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide)
    (le_of_not_gt hi)))
  have zero (x) (hx : a.Has x) : x i = 0 := by
    by_contra d
    exact Bool.false_ne_true (hi'.symm.trans ((Family.facts q hx i).1 d))
  rw [zero _ hx,zero _ hy,zero _ hz]
  exact (q i).model.diag _

def sites (b : Book) (c : ℕ) := fun i => chooseSite b (word 13 c i)

def costs (b : Book) (p : Plan) (use : Bool) (c : ℕ) : Prices :=
  ⟨fun i => (sites b c i).value,blockPrice b use,repay (sites b c) p.size⟩

def suitable (b : Book) (p : Plan) (use : Bool) (c : ℕ) : Prop :=
  (∀ i ∈ List.range p.size, (sites b c i).kind = p.shape i) ∧
  (use = true → 9 ≤ p.size ∧ ∀ i ∈ List.range 9, 3 ≤ i → word 13 c i = 0)

instance (b p use c) : Decidable (suitable b p use c) := by unfold suitable; infer_instance

private theorem ready (M : Frame b) {use : Bool} {c : ℕ}
    (hp : p.blocks = Insert.blocks use) (h : suitable b p use c) :
    ∃ D r, Prepared M (p := p) D (costs b p use c) r := by
  choose w u he using fun i => choose_ok M (word 13 c i)
  let D : Space p.shape := ⟨p.size,w,fun i => (he i).1.1⟩
  have e (i) := (he i).1.2
  have hz : use = true → Ordinary M D := by
    intro g
    refine ⟨h.2 g |>.1,?_⟩
    intro i l r
    have k := h.2 g
    have z := k.2 i (List.mem_range.mpr r) l
    refine ⟨?_,(he i).2 z⟩
    rw [← h.1 i (List.mem_range.mpr (r.trans_le k.1)),sites,z]
    rfl
  have pos (i) := (e i).2.1
  refine ⟨D,∏ i ∈ Finset.range p.size, u i,?_,blocks_ok hz hp,?_,
    Finset.prod_pos (fun i _ => pos i),upper (M := M) (D := D) (u := u) ?_⟩
  · intro i hi d
    exact Witness.single hi ((e i).1 d)
  · change M.L (repay (sites b c) p.size) _
    generalize p.size = n
    induction n with
    | zero => rw [Finset.range_zero,Finset.prod_empty,inv_one]; exact M.one
    | succ n ih =>
      rw [repay,Finset.prod_range_succ,mul_inv]
      exact ih.mul (e n).2.2.1
  · intro i hi
    rw [← h.1 i (List.mem_range.mpr hi)]
    exact (e i).2.2.2

def entry (b : Book) (p : Plan) (use : Bool) (a : Row) :=
  if suitable b p use a.sites then
    evaluate b p (costs b p use a.sites) a.weight a.split a.data
  else .zero

lemma entry_ok {use : Bool} (hp : p.blocks = Insert.blocks use) (h : p.check = true)
    (b : Book) (a : Row) : Proved b (entry b p use a) := by
  intro M m
  unfold entry
  split
  next g =>
    obtain ⟨D,r,e⟩ := ready M hp g
    exact evaluated e m h _ _ _
  · exact Bill.sound_zero

def run (b : Book) (p : Plan) (use : Bool) : List Row → Bill
  | [] => .zero
  | a::l => (entry b p use a).add (run b p use l)

theorem run_ok {use : Bool} (hp : p.blocks = Insert.blocks use) (h : p.check = true)
    (b : Book) (l : List Row) : Proved b (run b p use l) := by
  induction l with
  | nil => exact fun _ _ => Bill.sound_zero
  | cons a _ ih => exact Proved.plus (entry_ok hp h _ _) ih

end Shannon.Complete.Tilt
