module

public import Shannon.Alphabet

@[expose] public section

/-!
# From a grid certificate to the capacity

The first lists use the density at the right endpoint, plus a uniform
allowance for displacements. First let the grid grow, removing this
allowance and the gaps along the boundaries. What remains involves
only the rational quadrature rule and its certified error.
-/

namespace Shannon.TernaryCorner
open Finset Filter Topology Mesh
noncomputable section

theorem Major.diff {f : ℝ → ℝ} {a : ℝ} (h : Major (fun p => f p.1) a)
    {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |f u - f v| ≤ 2 * |u-v| * a := by
  let L : Test := {
    toFun g := g (u,0) - g (v,0)
    map_add' := by intros; simp; ring
    map_smul' := by intros; simp [mul_sub] }
  apply h.test L _ (by positivity)
  intro i j
  change |u^i*0^j - v^i*0^j| ≤ _
  rw [← sub_mul,abs_mul,abs_pow]
  apply (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (by norm_num))).trans
  apply (abs_pow_sub_pow_le _ _ _).trans
  apply (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) (max_le hu hv))).trans
  have l := exponent (i+j)
  push_cast at l
  rw [mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

namespace Tiles
variable {N : ℕ} {f : Density} {A : Trit → ℝ}

/-- Bounds sufficient for charging the first digit. -/
structure First (f : Density) (A : Trit → ℝ) : Prop where
  symmetry : Reflects f
  major : ∀ r, Major (fun p => f r p.1 ^ 6) (A r)

def baseCost (f : Density) (a : ℝ) := Quad.axis (expense f) + Quad.tol*a

def budget (f : Density) (a : ℝ) (N : ℕ) :=
  baseCost f a + (250*a+1)/(N:ℝ)

private def listWeight (f : Density) (a : ℝ) (N : ℕ) (r : Trit) (d : Fin (3*size N)) :=
  let t := (splitDigit N).symm d
  f (r+t.1) (endpt t.2) ^ 6 + 80*a/N

namespace First
variable (h : First f A)
include h

theorem nonneg : 0 ≤ ∑ i, A i := sum_nonneg fun i _ => (h.major i).nn

theorem full : Major (expense f) (∑ i, A i) :=
  Major.sum (v := fun i p => f i p.1 ^ 6) univ (fun _ _ => h.major _)

theorem base_nn : 0 ≤ baseCost f (∑ i, A i) := by
  apply add_nonneg _ (mul_nonneg Quad.tol_pos.le h.nonneg)
  change 0 ≤ ∑ i, Quad.mass i * (∑ r, f r (Quad.coord i)^6)
  exact sum_nonneg fun _ _ => mul_nonneg (Quad.mass_nn _)
    (sum_nonneg fun _ _ => Even.pow_nonneg (by decide : Even 6) _)

theorem cost_pos (hn : 0 < N) : 0 < budget f (∑ i, A i) N :=
  add_pos_of_nonneg_of_pos h.base_nn (by have := h.nonneg; positivity)

private theorem list_nn (N : ℕ) (x d) :
    0 ≤ listWeight f (∑ i, A i) N x d := by
  have := h.nonneg
  unfold listWeight
  positivity

private theorem cost (hn : 0 < N) (x) :
    ∑ d, listWeight f (∑ i, A i) N x d ≤ size N * budget f (∑ i, A i) N := by
  have l : 0 < (size N : ℝ) := by exact_mod_cast size_pos N
  have k : 0 < (N : ℝ) := by exact_mod_cast hn
  have w : (N : ℝ) ≤ size N := by exact_mod_cast (show N ≤ size N by unfold size; omega)
  let a := ∑ i, A i
  have ha : 0 ≤ a := h.nonneg
  have he : ∑ d, listWeight f a N x d = size N *
      (Quad.rowRule (size N) (expense f) + 240*a/N) := by
    rw [← Equiv.sum_comp (splitDigit N), Fintype.sum_prod_type]
    simp only [listWeight,Equiv.symm_apply_apply,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,show Fintype.card Trit = 3 from ZMod.card 3,Nat.cast_ofNat]
    rw [sum_comm]
    change _ = size N * ((∑ i : Fin (size N), (size N:ℝ)⁻¹ *
      (∑ r, f r (endpt i)^6)) + 240*a/N)
    simp_rw [show ∀ i : Fin (size N), (∑ r, f (x+r) (endpt i)^6) =
        ∑ r, f r (endpt i)^6 from fun i => Equiv.sum_comp (Equiv.addLeft x)
          (fun r => f r (endpt i)^6)]
    rw [← mul_sum]
    field_simp
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ l.le
  have t := (abs_le.mp (h.full.test _ _ (add_nonneg (by positivity) Quad.tol_pos.le)
    (Quad.row_tested (size_pos N)))).2
  rw [LinearMap.sub_apply] at t
  have e := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (by norm_num : (0:ℝ) ≤ 4) k w) ha
  change _ ≤ Quad.axis (expense f) + Quad.tol*a + (250*a+1)/(N:ℝ)
  change _ ≤ (4/(size N:ℝ)+Quad.tol)*a at t
  have u := div_nonneg ha k.le
  have u' := one_div_nonneg.mpr k.le
  simp only [div_eq_mul_inv] at t e u u' ⊢
  linarith only [t,e,u,u']

private theorem charge (a : Letter N) (r : Triple) (c : J) :
    (continuation f a).weight r ≤
      rate (∏ j, listWeight f (∑ i, A i) N (symbol a r j) (adjust (digit a j) j c)) := by
  let y (j) := law f (tile a).1 (Mesh.point (grid a)) j (r.val j)
  have l (j) : (y (spin (tile a).2 j))^6 ≤
      listWeight f (∑ i, A i) N (symbol a r j) (adjust (digit a j) j c) := by
    obtain ⟨d,e,k⟩ := adjusted a j c
    unfold y listWeight
    rw [← own h.symmetry, e]
    let u := symbol a r j + shift a j
    have t := Major.diff (f := fun x => f u x ^ 6) (h.major u) (centered_unit (tile a) (grid a) j) (endpt_unit d)
    rw [abs_sub_comm (centered _ _ _)] at t
    have v : A u ≤ ∑ i, A i := single_le_sum (fun i _ => (h.major i).nn) (mem_univ _)
    have est := mul_le_mul (mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 2))
      v (h.major u).nn (by positivity)
    rw [show 2 * (40 / (N:ℝ)) * (∑ i, A i) = 80 * (∑ i, A i) / N by ring] at est
    exact sub_le_iff_le_add'.mp ((abs_le.mp t).2.trans est)
  change (∏ j, y j)^4 ≤ _
  apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) (rate_nonneg _)
  rw [rate_cube,← pow_mul,show 4*3=6*2 by rfl,pow_mul,← prod_pow,
    ← Equiv.prod_comp (spin (tile a).2) (fun j => y j ^ 6)]
  exact pow_le_pow_left₀ (prod_nonneg fun _ _ => Even.pow_nonneg (by decide : Even 6) _)
    (prod_le_prod₀ (fun _ _ => Even.pow_nonneg (by decide : Even 6) _) (fun j _ => l j)) _

theorem bound (hn : 0 < N) (n : ℕ) :
    WordBound n (fun a : Letter N => continuation f a) 9
      ((size N * budget f (∑ i, A i) N)^2 * capacity corner) := by
  choose k hk using fun a : Letter N => sums a
  let p : Circle (fun a : Letter N => continuation f a) (3*size N)
      (size N * budget f (∑ i, A i) N) := {
    base := Nat.mul_pos (by decide) (size_pos N)
    pos := mul_pos (by exact_mod_cast size_pos N) (h.cost_pos hn)
    digit := digit
    out := k
    sum := hk
    guard := guard
    recover := decode
    input := symbol
    zero := zero_symbol
    same := symbol_inj
    F := listWeight f (∑ i, A i) N
    nn := h.list_nn N
    total := h.cost hn
    price := h.charge }
  exact p.bound n

end First

def Square (p : Point) := |p.1| ≤ 1 ∧ |p.2| ≤ 1
variable {n : ℕ} {s : J → FieldFn}

private theorem array_price (h : First f A)
    (pr : ∀ i p, Square p → Priced n (group f i p) (s i p)) (hn : 0 < N) :
    ∑ i, array N (s i) ≤
      ((1+12/(N:ℝ)) * budget f (∑ i, A i) N)^2 * capacity corner := by
  let B := budget f (∑ i, A i) N
  have cp : 0 < capacity corner := zero_lt_one.trans_le (one_le_capacity corner_diag)
  have l : (0:ℝ) < size N := by exact_mod_cast size_pos N
  have k : (0:ℝ) < N := by exact_mod_cast hn
  have w := (h.bound hn n).priced (v := fun t : Tag N => s t.2.1 (point t.1))
    (by norm_num) (by have := h.cost_pos hn; positivity)
    (fun t => (pr t.2.1 (point t.1) ⟨endpt_unit _,endpt_unit _⟩).turn_axes (spin t.2.2.1))
  rw [Fintype.sum_prod_type] at w
  simp only [Fintype.sum_prod_type (α₁ := J) (α₂ := Copies),sum_const,card_univ,
    copies_card,nsmul_eq_mul] at w
  change (∑ i, ∑ x : Grid N, 2 / (N:ℝ)^2 * s i (point x)) ≤ _
  rw [sum_comm]
  calc
    _ = (∑ x : Grid N, ∑ i, (648:ℝ) * s i (point x)) / (324*(N:ℝ)^2) := by
      simp only [← mul_sum]
      field_simp
      ring
    _ ≤ ((size N) * B)^2 * capacity corner / (324*(N:ℝ)^2) :=
      div_le_div_of_nonneg_right (by exact_mod_cast w) (by positivity)
    _ = _ := by
      simp only [size,B,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
      field_simp
      ring

/-- A finite sufficient condition. Both averages are over the rational
twenty-node rule, in one and two variables respectively. -/
theorem transfer {M : J → ℝ} (h : First f A)
    (pr : ∀ i p, Square p → Priced n (group f i p) (s i p))
    (hm : ∀ i, Major (s i) (M i)) :
    (∑ i, (Quad.plane (s i) - 5*Quad.tol*M i)) ≤
      baseCost f (∑ i, A i) ^ 2 * capacity corner := by
  let a := ∑ i, A i
  let u := ∑ i, (Quad.plane (s i) - 5*Quad.tol*M i)
  have van (c : ℝ) : Tendsto (fun N : ℕ => c / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto (budget f a) atTop (𝓝 (baseCost f a)) := by
    unfold budget
    simpa using (tendsto_const_nhds (x := baseCost f a)).add (van (250*a+1))
  have ht : Tendsto (fun N : ℕ => (1+12/(N:ℝ))*budget f a N) atTop
      (𝓝 (baseCost f a)) := by simpa using ((tendsto_const_nhds (x := 1)).add (van 12)).mul hb
  have left : Tendsto (fun N : ℕ => u - (8/(N:ℝ)) * ∑ i, M i) atTop (𝓝 u) := by
    simpa using (tendsto_const_nhds (x := u)).sub ((van 8).mul_const (∑ i, M i))
  apply le_of_tendsto_of_tendsto left ((ht.pow 2).mul_const (capacity corner))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  apply le_trans _ (array_price h pr hn)
  unfold u
  rw [mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  have e := (abs_le.mp ((hm i).test _ _
    (add_nonneg (by positivity) (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) Quad.tol_pos.le))
    (Quad.plane_tested hn))).1
  rw [LinearMap.sub_apply] at e
  linarith

end Tiles
end
end Shannon.TernaryCorner
