module

public import CompleteGraph.Explicit.Rescale
public import CompleteGraph.CubeLaw

@[expose] public section

/-!
# Log costs with independent ordinary letters

The six terms of the column test pay one indicator each. With shares
a,a,b it suffices to bound the two weighted log prices from below.
The expected log charges reduce to sums over the short list of trials.
-/

noncomputable section
namespace Shannon.Complete.Trial.Table.Explicit
open Finset Real

variable {n : ℕ} {x y a b T : ℝ}

def fit (z : Fin n) (w : Fin n → Row) {l m r : Lane Shape}
    (A : l.Query long z w) (B : m.Query long z w) (C : r.Query long z w)
    (h : Valid long l m r) (hx : 0 < x) (hy : 0 < y)
    (ha : -T ≤ a*log x) (hb : -T ≤ b*log y)
    (hA : A.price z = x) (hB : B.price z = x) (hC : C.price z = y) :
    FiniteColumns.Fit A.list B.list C.list z a a b T where
  l := l.left long z w A h.1
  m := m.middle long z w B h.2.1
  r := r.right long z w C h.2.2.1
  paid i := by
    fin_cases i <;>
      simp [Lane.left,Lane.middle,Lane.right,Lane.delta,Lane.component,hA,hB,hC,hx,hy,ha,hb]
  diag := (columnTest z w A B C h (rpow_zero _) (rpow_zero _) (rpow_zero _)).diag
  support := (columnTest z w A B C h (rpow_zero _) (rpow_zero _) (rpow_zero _)).support
  anchor := (columnTest z w A B C h (rpow_zero _) (rpow_zero _) (rpow_zero _)).anchor

structure Admissible (P : Profiles) (d : Deck) : Prop where
  counts : Counts P
  rows : d.all (fun t => decide (Good P t)) = true
  left : Balance P d Ticket.a false
  middle : Balance P d Ticket.b false
  right : Balance P d Ticket.c true
  mass : total d Ticket.mass = den

variable {P : Profiles} {d : Deck}

def expected (P : Profiles) (d : Deck) (f : Side) :=
  ∑ i : Index d, mix d i *
    log ((charge P (f (d.get i)).shape (f (d.get i)).mark:ℝ)/scale)

lemma mean (hx : 0 ≤ x) (hx' : x ≤ 1) (n : ℕ) (h : Counts P)
    (c : Bool) (f : Side) (hm : (draw d f).Marked (law h c) (mix d))
    (ho : (draw d f).Ordinary (law h c)) :
    FiniteColumns.fee (build hx hx' _ n long _ mix_nn hm ho) = expected P d f := by
  rw [FiniteColumns.fee,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [prob,build,draw,law]
  rw [← sum_mul,← mul_sum,joint_const,uniform_sum,one_pow,mul_one]

def cost (P : Profiles) (c : Bool) (n : ℕ) (x : ℝ) :=
  (H P c:ℝ)/scale * (1-x) + (U P c:ℝ)/(30*scale)*n*x

set_option maxHeartbeats 600000 in
theorem estimate (h : Admissible P d) (hn : 4 ≤ n) (hx : 0 < x) (hx' : x ≤ 1)
    (hy : 0 < y) (hy' : y ≤ 1) {s M : ℝ} (hs : 0 ≤ s)
    (ca : cost P false n x ≤ 1+s) (cc : cost P true n y ≤ 1+(-2*s))
    (ha : 0 ≤ a) (hab : a ≤ b) (one : a+a+b = 1)
    (ta : -T ≤ a*log x) (tb : -T ≤ b*log y)
    (e : a*(expected P d Ticket.a + expected P d Ticket.b) +
      b*expected P d Ticket.c + T ≤ M) : k n ≤ exp M := by
  have : NeZero n := ⟨by omega⟩
  have valid (i : Index d) : Good P (d.get i) :=
    of_decide_eq_true (List.all_eq_true.mp h.rows _ (List.get_mem _ _))
  have sum_eq : ∑ i, mix d i = 1 := by
    unfold mix
    rw [← sum_div,← Nat.cast_sum,← total_eq d Ticket.mass,h.mass,div_self den_pos.ne']
  have oa := ordinary h.counts false Ticket.a (d := d) fun i => (valid i).1
  have ob := ordinary h.counts false Ticket.b (d := d) fun i => (valid i).2.1
  have oc := ordinary h.counts true Ticket.c (d := d) fun i => (valid i).2.2.1
  have ma := marked h.counts false Ticket.a h.left
  have mb := marked h.counts false Ticket.b h.middle
  have mc := marked h.counts true Ticket.c h.right
  apply budget (build hx.le hx' _ n long _ mix_nn ma oa) s
    (build hx.le hx' _ n long _ mix_nn mb ob) (build hy.le hy' _ n long _ mix_nn mc oc)
    (T := T) (prob_nonneg mix_nn) (prob_sum sum_eq n) ha hab one hs
  · refine (build_cost _ _ _ _ _ _ _ ma oa).trans ?_
    rw [height_eq,density_eq]
    exact ca
  · refine (build_cost _ _ _ _ _ _ _ mb ob).trans ?_
    rw [height_eq,density_eq]
    exact ca
  · refine (build_cost _ _ _ _ _ _ _ mc oc).trans ?_
    rw [height_eq,density_eq]
    exact cc
  · rw [mean,mean,mean]
    exact e
  · rintro z ⟨i,w⟩
    exact ⟨fit z w (standard hx.le hx' _ _) (standard hx.le hx' _ _)
      (standard hy.le hy' _ _) (valid i).2.2.2 hx hy ta tb rfl rfl rfl⟩

end Shannon.Complete.Trial.Table.Explicit
