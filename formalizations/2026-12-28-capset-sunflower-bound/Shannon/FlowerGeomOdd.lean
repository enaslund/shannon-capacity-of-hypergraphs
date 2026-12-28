module

public import Shannon.FlowerGeomBlocks
public import Shannon.AdmValCost

@[expose] public section

/-!
# A signed tag on the four-position odd layer

The first four masks of `side` are the triples, in order of their
missing position, and the last four are the corresponding singletons.
The first two branches of the signed split reserve triple 3, while
the last reserves triple 2.
-/

noncomputable section
namespace Shannon.Flower.Mask.Odd
open Tensor Region Adm.Partition
open Adm.Partition.Tree (leaf pair tri)

private def reads (x y z : Fin 8) := Reads (side.get x) (side.get y) (side.get z)
private instance (x y z) : Decidable (reads x y z) := by unfold reads; infer_instance

private def slot (n : ℕ) := (Fin.ofNat 8 (n/3),Fin.ofNat 3 n)
private def point (i j : ℕ) := leaf (3*i+j)
private def plus := pair false 0
private def sun := pair true 0

private def low (j : ℕ) := plus (point 7 j) (sun (point 3 j)
  (plus (plus (point 4 j) (point 5 j)) (point 6 j)))

private def high (j : ℕ) := sun (plus (point 0 j) (point 1 j)) (point 2 j)

private def lastLow := plus (point 6 2) (sun (point 2 1)
  (plus (plus (point 4 2) (point 5 2)) (point 7 2)))

private def lastHigh := sun (plus (point 0 1) (point 1 1)) (point 3 2)

private def plan :=
  tri 0 (low 0) (sun (high 2) (plus (low 1) (high 0))) (sun lastHigh lastLow)

variable {T : Graph} (V : Global T)

private def space : Host (Fin 8) := ⟨reads,fun _ => 1⟩

private lemma budget : AdmVal.Budget V space (G V) :=
  ⟨fun _ => zero_le_one,.inl ⟨block side (by decide),le_rfl,id,
    fun _ _ _ => id,fun _ => by simp [block,space]⟩⟩

set_option maxHeartbeats 2000000 in
theorem bound {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : Target.A V a b c = 1) : Wide.oddTag V a b c ≤ G V := by
  have p : Nonneg ![a,b,c] := by intro i; fin_cases i <;> simp <;> positivity
  have x := (budget V).pair (AdmVal.Budget.model V Target.signed p)
  have z := x.tree slot (R := together reads (Ak 2)) (fun _ _ _ e => e)
    (t := plan) (by decide +kernel)
  have d {y : ℝ} (hy : 0 < y) : Target.S V (y+y) y = y*Target.S V 2 1 := by
    rw [← S_mul V hy.le]
    ring_nf
  have t {y : ℝ} (hy : 0 < y) : y+Target.S V y (y+y+y) = y*(1+Target.S V 1 3) := by
    rw [mul_add,← S_mul V hy.le]
    ring_nf
  simp only [plan,low,high,lastLow,lastHigh,sun,plus,point,
    Adm.Partition.Tree.run,exactPrices,↓reduceIte] at z
  norm_num [cross,ground,space,slot,Fin.ofNat] at z
  change _ ≤ G V * Target.A V a b c at z
  rw [h,mul_one,t ha,t hb,d hc,d ha] at z
  unfold Wide.oddTag
  ring_nf at z ⊢
  exact z

end Shannon.Flower.Mask.Odd
