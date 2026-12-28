module

public import Shannon.FlowerSources
public import Shannon.AdmValProgram

@[expose] public section

/-!
# Signed products with a distinguished shell

A parity program can combine signed factors supplied by any of the
geometric restrictions or supporting points. Each source is paid once.
If a shell is present the last factor costs at most the first six-site arm.
-/

namespace Shannon.Flower.Wide
open Tensor Target Schedule

structure Star where
  factors : List ℕ
  mark : Bool
  plan : AdmVal.Plan
  gate : ℕ

namespace Star

variable (f : Star) (b : Book)

def source (i : ℕ) := b.source (f.factors[i]?.getD 0)

def input (i : ℕ) : Adm.Sign → Quote :=
  let z := f.source b i
  ![z.x,z.y,z.z]

def refund : ℕ → Quote
  | 0 => 1
  | n+1 => refund n * (f.source b n).disc

def price :=
  let out := AdmVal.run b.ops (f.input b) f.plan f.factors.length f.mark
  let d := f.refund b f.factors.length * (if f.mark then b.inv 0 else 1)
  b.tri f.gate (out 0) (out 1) (out 2) * d

end Star

namespace Panel
variable {b : Book} (M : Panel b)

private lemma markedPrice (m : Bool) :
    ∃ v, M.L (if m then b.inv 0 else 1) v ∧
      (if m then shellCost M.V 6 1 10 else 1) * v ≤ 1 := by
  cases m
  · exact ⟨_,M.one,(one_mul _).le⟩
  · refine ⟨_,M.pInv,?_⟩
    simp only [↓reduceIte]
    rw [mul_inv_le_iff₀ (zero_lt_one.trans_le M.g.pP),one_mul]
    exact M.g.hP

lemma star (f : Star) : M.L (f.price b) 1 := by
  have h (i : ℕ) : M.Active (f.source b i) := M.source _
  unfold Active at h
  choose a c d e h using h
  let w : Adm.Partition.Assignment := fun i => ![a i,c i,d i]
  have input (i j) : M.L (f.input b i j) (w i j) := by
    fin_cases j
    · exact (h i).1.x
    · exact (h i).1.y
    · exact (h i).1.z
  have pos (i : ℕ) : ∃ j, 0 < w i j := by
    rcases (h i).2.1 with l|l|l
    · exact ⟨0,l⟩
    · exact ⟨1,l⟩
    · exact ⟨2,l⟩
  have refund (n : ℕ) : M.L (f.refund b n) (∏ i ∈ Finset.range n, e i) := by
    induction n with
    | zero => rw [Finset.range_zero,Finset.prod_empty]; exact M.one
    | succ n ih =>
      rw [Finset.prod_range_succ]
      exact ih.mul (h n).1.disc
  have price (n : ℕ) :
      (∏ i ∈ Finset.range n, signed.price M.V (w i)) * (∏ i ∈ Finset.range n, e i) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    refine (Finset.prod_le_prod₀ (g := fun _ => (1:ℝ)) ?_ ?_).trans_eq (by simp)
    · exact fun i _ => mul_nonneg (signed.nonneg M.V _) (h i).1.disc.nonneg
    · exact fun i _ => (h i).2.2
  obtain ⟨x,y,z,u,hx,hy,hz⟩ := M.sound.bound input f.plan f.factors.length f.mark
    (fun i _ => pos i)
  obtain ⟨t,r,k⟩ := M.markedPrice f.mark
  have l := refund f.factors.length
  apply ((M.tri f.gate hx hy hz).mul (l.mul r)).mono
  refine (mul_le_mul_of_nonneg_right u (mul_nonneg l.nonneg r.nonneg)).trans ?_
  rw [mul_comm (∏ i ∈ Finset.range f.factors.length, e i),mul_mul_mul_comm]
  have t0 : 0 ≤ (∏ i ∈ Finset.range f.factors.length, signed.price M.V (w i)) :=
    Finset.prod_nonneg fun i _ => signed.nonneg M.V _
  exact (mul_le_mul k (price _) (mul_nonneg t0 l.nonneg) zero_le_one).trans_eq (one_mul _)

end Panel
end Shannon.Flower.Wide
