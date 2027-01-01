module

public import CompleteGraph.Tilt.Gates
public import Shannon.FlowerNest
public import Shannon.FlowerLayers

@[expose] public section

/-!
# Comparisons without a distinguished weight

The four-position layers and the nested comparisons contain no
occurrences of the unit binary input. The proofs below instantiate
FlowerLayers and FlowerNest at an arbitrary target weight.
-/

namespace Shannon.Complete.Tilt
open Tensor Target Flower Flower.Wide Flower.Stream

open Mask in
private lemma odd_le {T : Graph} (V : Global T) :
    S V (S V 2 1) (S V 1 3 + 1) ≤ G V := by
  have a := row V (fun _ => show (0:ℝ) < 1 from one_pos) (l := [58,54]) (by decide)
  have c := row V (fun _ => show (0:ℝ) < 1 from one_pos) (l := [6,10,18]) (by decide)
  have atSite (i : ℕ) := single V (w := Mask.unit) (x := i) one_pos
  have r := ((atSite 30).ord c (by decide)).sum (atSite 34) (by decide)
  have s := ((a.ord (atSite 46) (by decide)).ord r (by decide)).bound (by decide)
  norm_num [Mask.unit] at s
  exact s

namespace Frame
variable {b : Book} (M : Frame b)

private lemma unit_four (i : ℕ) :
    Adm.K M.V (M.x i .corner 0) (M.x i .corner 1) (M.x i .corner 2) (M.x i .corner 3) = 1 := by
  let x := M.x i .corner
  have e : (![x 0,x 1,x 2,x 3] : Fin 4 → ℝ) = x := by funext j; fin_cases j <;> rfl
  exact (congrArg (Adm.evenModel.price M.V) e).trans (M.law i .corner).unit

private lemma finish (i j h : ℕ) (k : ℕ → ℕ) {r : Quote} {a : ℝ} (hr : M.L r a)
    (e : Mask.Pay M.V (Mask.tagged (M.axis i) (M.axis j) 1) Mask.beam a) :
    M.L (b.layer k i j h r) 1 := by
  have t := M.tick i
  have w := M.tick j
  have u := M.point h .bin 0
  have z := M.point h .bin 1
  have d := M.sun (k 0) ((t.mul w).mul (M.one.add u)) ((w.add M.one).add (t.mul u))
  have v := M.sun (k 1) d (t.add (u.mul (M.fee j)))
  have p := M.sun (k 3) (M.four.mul hr) (M.sun (k 2) v (u.add (z.mul hr)))
  have q := M.sun (k 5) (M.sun (k 4) p M.one) (M.one.add z)
  have f := M.sun (k 7) (M.sun (k 6) q (M.one.add z)) M.one
  have l := Mask.Pairs.extended_le (M.axis_pos i) (M.axis_pos j) (M.xp _ _ _) (M.xp _ _ _)
    (M.unit_pair h) e
  rw [mul_right_comm] at l
  exact M.pay_block 5 (M.charge j (M.charge i f l) le_rfl) le_rfl

theorem layer (s : Layer) : M.L (Layer.price b s) 1 := by
  cases s with
  | odd g =>
    let k := word 12 g
    have a := M.sun (k 2) (M.sun (k 0) M.two M.one) ((M.sun (k 1) M.one M.three).add M.one)
    exact M.pay_block 6 a (odd_le M.V)
  | wide i j h l g =>
    let k := word 12 g
    have t := M.tick i
    have w := M.tick j
    have a := M.point l .corner 0
    have c := M.point l .corner 1
    have d := M.point l .corner 2
    have e := M.point l .corner 3
    have f := M.sun (k 0) (((t.mul w).mul c).add (t.mul d))
      ((t.mul c).add ((w.mul a).mul (M.fee i)))
    have r := M.sun (k 2) ((w.mul e).mul (M.fee i))
      (M.sun (k 1) f ((t.mul a).add (w.mul c)))
    exact M.finish i j h (fun n => k (n+3)) r (Mask.Corner.beam_tagged M.V
      (M.axis_pos i) (M.axis_pos j) (M.xp _ _ _) (M.xp _ _ _) (M.xp _ _ _) (M.xp _ _ _)
      (M.unit_four l))
  | stairs i j h l m n g =>
    let k := word 12 g
    have t := M.tick i
    have w := M.tick j
    have a := M.point l .corner 0
    have c := M.point l .corner 1
    have d := M.point l .corner 2
    have e := M.point l .corner 3
    have x := M.point m .bin 0
    have y := M.point m .bin 1
    have u := M.point n .bin 0
    have v := M.point n .bin 1
    have r := M.sun (k 0) ((t.mul w).mul d) ((t.mul w).mul c)
    have r := M.sun (k 1) r (((t.mul e).mul x).add ((t.mul w).mul a))
    have r := M.sun (k 2) r ((((t.mul a).mul x).add ((t.mul c).mul x)).add ((w.mul e).mul u))
    have r := M.sun (k 3) r ((((t.mul e).mul y).add ((w.mul a).mul u)).add ((w.mul c).mul u))
    have r := M.sun (k 4) r ((((t.mul a).mul y).add ((t.mul c).mul y)).add ((w.mul e).mul v))
    have r := M.sun (k 5) r (((w.mul a).mul v).add ((w.mul c).mul v))
    exact M.finish i j h (fun i => k (i+6)) r (Mask.Corner.beam_stairs M.V
      (M.axis_pos i) (M.axis_pos j) (M.xp _ _ _) (M.xp _ _ _) (M.xp _ _ _) (M.xp _ _ _)
      (M.xp _ _ _) (M.xp _ _ _) (M.xp _ _ _) (M.xp _ _ _)
      (M.unit_four l) (M.unit_pair m) (M.unit_pair n))

end Frame

namespace Reprice
open Schedule

noncomputable section
variable {b : Book} (f : NestPlan) (M : Frame b)

def axisOf (i : ℕ) := M.axis (f.tag i)
def maskWeight := Mask.digits (axisOf f M) 0 7

private lemma range_eq (n : ℕ) : Finset.Ico 0 n = Finset.range n := by
  ext
  simp

private lemma mass_ok (x : ℕ) : M.L (f.mass b x) (maskWeight f M x) := by
  unfold maskWeight Mask.digits NestPlan.mass
  rw [range_eq]
  generalize (7:ℕ) = n
  induction n with
  | zero => rw [Finset.range_zero,Finset.prod_empty]; exact M.one
  | succ n ih =>
    rw [NestPlan.part,Finset.prod_range_succ]
    split
    · exact ih.mul (M.tick (f.tag n))
    · rw [mul_one]; exact ih

private lemma row_ok (l : List ℕ) : M.L (f.row b l) (l.map (maskWeight f M)).sum := by
  suffices ∀ {q : Quote} {a : ℝ}, M.L q a →
      M.L (l.foldl (fun z x => z + f.mass b x) q) (a+(l.map (maskWeight f M)).sum) by
    simpa only [NestPlan.row,zero_add] using this M.zero
  induction l with
  | nil =>
    intro q a h
    rw [List.map_nil,List.sum_nil,add_zero]
    exact h
  | cons x l ih =>
    intro q a h
    rw [List.foldl_cons,List.map_cons,List.sum_cons,← add_assoc]
    exact ih (M.plus h (mass_ok f M x))

private lemma exit_ok (e : Option ℕ) (k : ℕ) {a c d : Quote} {u v w : ℝ}
    (ha : M.L a u) (hc : M.L c v) (hd : M.L d w) :
    M.L (NestPlan.exit b e k a c d) (A M.V u v w) := by
  cases e with
  | none => exact M.tri k ha hc hd
  | some i =>
    have x := M.point i .bin 0
    have y := M.point i .bin 1
    have h := AdmVal.END M.V ha.nonneg hd.nonneg hc.nonneg x.nonneg y.nonneg
    rw [M.unit_pair,mul_one,A_swap] at h
    exact (M.sun (k/2048) (M.sun (k%2048) (x.mul hc) (M.plus (x.mul ha) (y.mul hd)))
      (y.mul ha)).mono h

lemma visit_ok (e : Option ℕ) (t : Mask.Tree) (j : ℕ) :
    M.L (f.visit b e t j).1 (t.eval M.V (maskWeight f M)) := by
  induction t generalizing j with
  | row l => exact row_ok f M l
  | add t u ht hu => exact M.plus (ht j) (hu _)
  | ord t u ht hu => exact M.sun _ (ht j) (hu _)
  | signed t u v ht hu hv => exact exit_ok M e _ (ht j) (hu _) (hv _)

lemma settle_ok {q : Quote} {a : ℝ} (h : M.L q a) (n : ℕ) :
    M.L (f.settle b q n) (a * (Mask.cost M.V (axisOf f M) 0 n)⁻¹) := by
  unfold Mask.cost
  rw [range_eq]
  induction n with
  | zero => rw [Finset.range_zero,Finset.prod_empty,inv_one,mul_one]; exact h
  | succ n ih =>
    rw [NestPlan.settle,Finset.prod_range_succ,mul_inv,← mul_assoc,axisOf,M.fee_eq,inv_inv]
    exact ih.mul (M.point _ _ _)

lemma price_ok : M.L (NestPlan.price b f) 1 := by
  have hl := visit_ok f M (some (f.tag 7)) Nest.left 0
  let j := (f.visit b (some (f.tag 7)) Nest.left 0).2
  have hr := visit_ok f M (some (f.tag 8)) Nest.right j
  let l := (f.visit b (some (f.tag 8)) Nest.right j).2
  have ho := visit_ok f M none Nest.other l
  let k := (f.visit b none Nest.other l).2
  have x := row_ok f M [1,2,4,8,16,32,64]
  have high := M.tri (f.gate k) x hl hr
  have half : M.L (.ratio 1 2) (1/2) := by
    simpa only [Nat.cast_one,Nat.cast_ofNat] using
      (Quote.Valid.ratio (x := M.delta) (m := 1) (by decide : 0 < 2))
  have a := (M.plus (row_ok f M Nest.lowLeft) (row_ok f M Nest.lowRight)).mul half
  rw [← mul_div_assoc,mul_one] at a
  have lo := M.house (f.gate (k+1)) (row_ok f M Nest.lowCenter) (mass_ok f M 127) a a
  have low := M.sun (f.gate (k+2)) lo ho
  have q := M.tri (f.gate (k+3)) M.one high low
  have pos : 0 < Mask.cost M.V (axisOf f M) 0 7 := by
    apply Finset.prod_pos
    exact fun _ _ => zero_lt_one.trans_le (ordered.lower M.V ![_,1] 1)
  apply (settle_ok f M q 7).mono
  rw [mul_inv_le_iff₀ pos,one_mul]
  exact Nest.nest M.V (axisOf f M) (fun _ => M.axis_pos _)

end
end Reprice

theorem Frame.nest {b : Book} (M : Frame b) (f : NestPlan) : M.L (NestPlan.price b f) 1 :=
  Reprice.price_ok f M

end Shannon.Complete.Tilt
