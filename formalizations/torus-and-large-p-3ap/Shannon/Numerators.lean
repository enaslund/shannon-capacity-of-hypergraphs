module

public import Shannon.Sampling

@[expose] public section

/-! # Numerators of the two barycentric moments -/

namespace Shannon
open Set

lemma Spline.avg_pair (f : Spline) (x y) :
    f.avg 0 x y = f.moment x y + f.moment y x := by
  rcases eq_or_ne x y with h|h
  · rw [h,avg,moment,ite_eq_left rfl,ite_eq_left rfl,integral]; ring
  simp only [moment,avg,ite_eq_right h,ite_eq_right (Ne.symm h)]
  field_simp
  ring

namespace Table.Sample
variable (s t : Sample)

def gap := Nat.sub (Nat.add (Nat.mul s.x s.x) (Nat.mul t.x t.x))
  (Nat.mul 2 (Nat.mul s.x t.x))
def advance (T : Table) :=
  let w := Nat.mul (Nat.mul 3 T.n) t.a
  Nat.sub (Nat.add s.b (Nat.mul w t.x)) (Nat.add t.b (Nat.mul w s.x))

noncomputable section
variable {s t} {T : Table} {D : ℕ} {x y : ℝ}

lemma value_sub {a b : ℕ} {r : ℝ} (hr : 0 ≤ r) (he : (a:ℝ)-b = r) :
    ((a-b:ℕ):ℝ) = r := by
  have h : b ≤ a := by exact_mod_cast (sub_nonneg.mp (he.symm ▸ hr) : (b:ℝ) ≤ a)
  rw [Nat.cast_sub h,he]

lemma gap_eq (s t : Sample) : (s.gap t:ℝ) = (t.x-(s.x:ℝ))^2 := by
  change ((s.x*s.x+t.x*t.x-2*(s.x*t.x):ℕ):ℝ) = _
  apply value_sub (sq_nonneg _); push_cast; ring

lemma gap_swap (s t : Sample) : s.gap t = t.gap s := by
  apply Nat.cast_injective (R := ℝ)
  rw [gap_eq,gap_eq]; ring

lemma moment_pos (h : T.Valid) (x y) : 0 ≤ T.spline.moment x y := by
  rw [← Spline.mean_moment]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro u hu
  refine mul_nonneg hu.1 (le_trans ?_ (h.inc.bounds _).1)
  change 0 ≤ Table.num _; unfold Table.num; positivity

lemma advance_eq (h : T.Valid) (a : At T D s x) (b : At T D t y) :
    (s.advance t T:ℝ) = T.spline.moment x y * (6000000000*T.n^2*D*s.gap t) := by
  change ((s.b+3*T.n*t.a*t.x-(t.b+3*T.n*t.a*s.x):ℕ):ℝ) = _
  apply value_sub (mul_nonneg (moment_pos h x y) (by positivity))
  rw [gap_eq]
  push_cast
  rw [a.pos,b.pos,a.second,b.second,b.first]
  rcases eq_or_ne x y with hx|hx
  · rw [hx]; ring
  rw [Spline.moment,ite_eq_right hx,Spline.avg,ite_eq_right hx]
  field_simp
  ring

end
end Table.Sample
end Shannon
