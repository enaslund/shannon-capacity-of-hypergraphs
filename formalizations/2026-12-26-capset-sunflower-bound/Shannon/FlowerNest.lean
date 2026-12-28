module

public import Shannon.FlowerPaths
public import Shannon.FlowerGeomNest

@[expose] public section

/-!
# Seven-position restriction with nested signed inputs

The high input uses separate signed comparisons for each of its arms.
The lower shell takes the average of the two ten-element sums. The two
route costs are settled inside their branches. The seven common binary
positions are paid only after the last signed comparison.
-/

namespace Shannon.Flower.Wide
open Tensor Target Schedule

structure NestPlan where
  tags : ℕ
  tape : ℕ
  left : End
  right : End
  other : End
  last : End
  high : Route
  low : Route

namespace NestPlan
variable (f : NestPlan) (b : Book)

/-- Only the tags of the outer seven positions are used in this frame. -/
def frame : Route := ⟨7,false,f.tags,0,[],0,0⟩

def part (x : ℕ) : ℕ → Quote
  | 0 => 1
  | n+1 => if x.testBit n then part x n * f.frame.factor b n else part x n

def mass (x : ℕ) := f.part b x 7

def row (l : List ℕ) := l.foldl (fun z x => z + f.mass b x) .idle

/-- Read ordered gate selectors in postorder. Each of the three
subtrees used here has its own signed ending. -/
def visit (e : End) : Mask.Tree → ℕ → Quote × ℕ
  | .row l,j => (f.row b l,j)
  | .add t u,j =>
    let a := visit e t j
    let c := visit e u a.2
    (a.1+c.1,c.2)
  | .ord t u,j =>
    let a := visit e t j
    let c := visit e u a.2
    (b.sun (word 12 f.tape c.2) a.1 c.1,c.2+1)
  | .signed t u v,j =>
    let a := visit e t j
    let c := visit e u a.2
    let d := visit e v c.2
    (e.short b ⟨a.1,c.1,d.1,1⟩,d.2)

def price :=
  let l := f.visit b f.left Nest.left 0
  let r := f.visit b f.right Nest.right l.2
  let o := f.visit b f.other Nest.other r.2
  let high := f.high.onSigned b (f.row b [1,2,4,8,16,32,64]) l.1 r.1
  let arm := (f.row b Nest.lowLeft + f.row b Nest.lowRight) * Quote.ratio 1 2
  let lo := f.low.onShell b (f.row b Nest.lowCenter) (f.mass b 127) arm
  let low := b.sun (word 12 f.tape o.2) lo o.1
  f.frame.refund b (f.last.short b ⟨1,high,low,1⟩) 7

noncomputable section
variable {b} (M : Panel b)

def w := Mask.digits (f.frame.weight M) 0 7

private lemma positive (x : ℕ) : 0 < f.w M x := by
  unfold w Mask.digits
  apply Finset.prod_pos
  intro i _
  split
  · exact f.frame.positive M _
  · exact zero_lt_one

private lemma range_eq (n : ℕ) : Finset.Ico 0 n = Finset.range n := by
  ext
  simp

private lemma mass_ok (x : ℕ) : M.L (f.mass b x) (f.w M x) := by
  unfold w Mask.digits mass
  rw [range_eq]
  generalize (7:ℕ) = n
  induction n with
  | zero => rw [Finset.range_zero,Finset.prod_empty]; exact M.one
  | succ n ih =>
    rw [part,Finset.prod_range_succ]
    split
    · exact ih.mul (f.frame.paid M n)
    · rw [mul_one]; exact ih

private lemma row_pos {l : List ℕ} (hl : l ≠ []) : 0 < (l.map (f.w M)).sum := by
  apply List.sum_pos
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact f.positive M i
  · simpa using hl

private lemma row_ok (l : List ℕ) : M.L (f.row b l) (l.map (f.w M)).sum := by
  suffices ∀ {q : Quote} {a : ℝ}, M.L q a →
      M.L (l.foldl (fun z x => z + f.mass b x) q) (a+(l.map (f.w M)).sum) by
    simpa only [row,zero_add] using this M.zero
  induction l with
  | nil =>
    intro q a h
    rw [List.map_nil,List.sum_nil,add_zero]
    exact h
  | cons x l ih =>
    intro q a h
    rw [List.foldl_cons,List.map_cons,List.sum_cons,← add_assoc]
    exact ih (M.plus h (f.mass_ok M x))

lemma visit_ok (e : End) (t : Mask.Tree) (j : ℕ) :
    M.L (f.visit b e t j).1 (t.eval M.V (f.w M)) := by
  induction t generalizing j with
  | row l => exact f.row_ok M l
  | add t u ht hu => exact M.plus (ht j) (hu _)
  | ord t u ht hu => exact M.sun _ (ht j) (hu _)
  | signed t u v ht hu hv => exact Panel.signed_end e (ht j) (hu _) (hv _)

lemma price_ok : M.L (f.price b) 1 := by
  let v := f.frame.weight M
  have hl := f.visit_ok M f.left Nest.left 0
  let j := (f.visit b f.left Nest.left 0).2
  have hr := f.visit_ok M f.right Nest.right j
  let k := (f.visit b f.right Nest.right j).2
  have ho := f.visit_ok M f.other Nest.other k
  let t := (f.visit b f.other Nest.other k).2
  have x := f.row_ok M [1,2,4,8,16,32,64]
  have pl := (Nest.left.sound M.V (f.positive M) (by decide +kernel)).pos
  have pr := (Nest.right.sound M.V (f.positive M) (by decide +kernel)).pos
  have high := f.high.signed_ok M x hl hr (f.row_pos M (by decide)) pl pr
  have half : M.L (.ratio 1 2) (1/2) := by
    simpa only [Nat.cast_one,Nat.cast_ofNat] using
      (Quote.Valid.ratio (x := M.delta) (m := 1) (by decide : 0 < 2))
  have a := (M.plus (f.row_ok M Nest.lowLeft) (f.row_ok M Nest.lowRight)).mul half
  rw [← mul_div_assoc,mul_one] at a
  have pa := div_pos (add_pos (f.row_pos M (l := Nest.lowLeft) (by decide))
    (f.row_pos M (l := Nest.lowRight) (by decide))) (by norm_num : (0:ℝ) < 2)
  have lo := f.low.shell_ok M (f.row_ok M Nest.lowCenter) (f.mass_ok M 127) a
    (f.row_pos M (by decide)) (f.positive M 127) pa
  have low := M.sun (word 12 f.tape t) lo ho
  have q := Panel.signed_end f.last M.one high low
  apply (f.frame.refund_ok M q 7).mono
  rw [mul_inv_le_iff₀ (f.frame.cost_pos M _),one_mul]
  have bound := Nest.nest M.V v (f.frame.positive M)
  unfold Mask.cost at bound
  rw [range_eq] at bound
  simp only [Route.cost,← section_one]
  exact bound

end
end NestPlan

end Shannon.Flower.Wide
