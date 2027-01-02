module

public import SevaLev.Residual

/-!
# The two parts of the residual block times a binary letter

In the low part a color class splits into 27 choices of trits
for each of seven cells. In the high part one can choose two
vertical Lev letters for each cell and each of nine spare pairs.
The cell (2,0) contributes a single binary letter to each part.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lev

abbrev Extra (n : ℕ) := Fin n ⊕ Unit

def lowCell : Extra 6 → Pair := Sum.elim ordinary (fun _ => (2,0))
def highCell : Extra 2 → Pair := Sum.elim deleted (fun _ => (2,0))

lemma low_injective : Function.Injective lowCell := by unfold Function.Injective; decide +kernel
lemma high_injective : Function.Injective highCell := by unfold Function.Injective; decide +kernel

variable {c l z s : ℝ}

private def monochrome (d : F) (x : Residue × Fin 2) := portion 0 x ∧ color x.1 = d

private def lowerFiber (d : F) (i : Extra 6 × Triple) (x : Residue × Fin 2) :=
  portion 0 x ∧ x.1 = paint (lowCell i.1) d i.2

private lemma lower_fiber (hs : WeightedRate S2 ![1,z] s) (d : F) (i : Extra 6 × Triple) :
    Supports space (weight z) (lowerFiber d i) (Sum.elim (fun _ => s) (fun _ => 1) i.1) := by
  rcases i with ⟨i|⟨⟩,t⟩
  · refine hs.embed (fun j => (paint (ordinary i) d t, j)) ?_
      (fun _ _ _ _ _ _ h => h.2) (fun _ _ => rfl)
    intro j _
    exact ⟨by simp [portion, part, ordinary_spec.2, side], rfl⟩
  · exact Supports.point (x := (paint (2,0) d t, 0))
      ⟨by simp [portion, part]; decide, rfl⟩ zero_le_one rfl

private lemma color_can (hs : WeightedRate S2 ![1,z] s) (d : F) :
    Supports space (weight z) (monochrome d) (27 * (1 + 6 * s)) := by
  have eq : (∑ i : Extra 6 × Triple, Sum.elim (fun _ => s) (fun _ => 1) i.1) =
      27 * (1 + 6 * s) := by
    simp [Fintype.sum_prod_type, Fintype.sum_sum_type, Triple, Pair, F]
    ring
  rw [← eq]
  apply Supports.fibers (lower_fiber hs d)
  · rintro i x ⟨h,hx⟩
    exact ⟨h, by rw [hx, color_paint]⟩
  rintro i j k x y z ⟨_,hx⟩ ⟨_,hy⟩ ⟨_,hz⟩ ⟨q,_⟩
  rw [hx,hy,hz] at q
  have ok (l : Extra 6 × Triple) : kind (cell (paint (lowCell l.1) d l.2)) ≠ 2 := by
    rw [cell_paint]
    rcases l with ⟨m|⟨⟩,_⟩
    · simp [lowCell, ordinary_spec.2]
    · exact (by decide : (1 : F) ≠ 2)
  have inj : Function.Injective (fun l : Extra 6 × Triple => paint (lowCell l.1) d l.2) :=
    fun _ _ e => Prod.ext (low_injective (by simpa only [cell_paint] using congrArg cell e))
      (congrArg Prod.fst e)
  obtain ⟨e,f⟩ := (q.rainbow (ok i) (ok j) (ok k)).2 (by simp)
  exact ⟨inj e, inj f⟩

lemma low (hc : Rate C3 c) (hs : WeightedRate S2 ![1,z] s) :
    Supports space (weight z) (portion 0) (27 * c * (1 + 6 * s)) := by
  rw [mul_right_comm]
  refine Supports.uniform hc (color_can hs) (fun _ _ h => h.1) ?_ (color_can hs 0).1
  rintro i j k x y z ⟨hx,rfl⟩ ⟨hy,rfl⟩ ⟨hz,rfl⟩ ⟨h,_⟩
  have good (u : Residue × Fin 2) (e : portion 0 u) : kind (cell u.1) ≠ 2 := by
    intro a
    simp [portion, part, a, side] at e
  exact (h.rainbow (good _ hx) (good _ hy) (good _ hz)).1

private def upperFiber (i : Extra 2 × Pair) (x : Residue × Fin 2) :=
  portion 1 x ∧ cell x.1 = highCell i.1 ∧ spare x.1 = i.2

private lemma upper_fiber (hz : 0 < z) (hl : Rate L3 l) (hs : WeightedRate S2 ![1,z] s)
    (i : Extra 2 × Pair) :
    Supports space (weight z) (upperFiber i) (l ^ 2 * Sum.elim (fun _ => s) (fun _ => z) i.1) := by
  let P (j : Fin 2) := side (kind (highCell i.1)) j = 1
  have H : Supports S2 ![1,z] P (Sum.elim (fun _ => s) (fun _ => z) i.1) := by
    unfold P
    rcases i with ⟨j|⟨⟩,_⟩
    · simpa [highCell, deleted_spec.2, side] using hs
    · exact Supports.point (x := 1) rfl hz.le rfl
  rw [mul_comm]
  refine Supports.uniform hl.pair (P := fun t x => upperFiber i x ∧ vertical x.1 = t)
    ?_ (fun _ _ e => e.1) ?_ H.1
  · intro t
    refine H.embed (fun j => (fill (highCell i.1) t i.2,j)) ?_
      (fun _ _ _ _ _ _ e => e.2) (fun _ _ => rfl)
    exact fun j e => ⟨⟨by simpa only [P,portion,part,cell_fill] using e, cell_fill .., rfl⟩,rfl⟩
  · rintro _ _ _ x y z ⟨⟨_,a,_⟩,rfl⟩ ⟨⟨_,b,_⟩,rfl⟩ ⟨_,rfl⟩ e
    exact (e.1.vertical (a.trans b.symm)).1

lemma high (hz : 0 < z) (hl : Rate L3 l) (hs : WeightedRate S2 ![1,z] s) :
    Supports space (weight z) (portion 1) (9 * l ^ 2 * (z + 2 * s)) := by
  have eq : (∑ i : Extra 2 × Pair, l ^ 2 * Sum.elim (fun _ => s) (fun _ => z) i.1) =
      9 * l ^ 2 * (z + 2 * s) := by
    simp [Fintype.sum_prod_type, Fintype.sum_sum_type, Pair, F]
    ring
  rw [← eq]
  apply Supports.fibers (upper_fiber hz hl hs) (fun _ _ h => h.1)
  rintro i j k x y z ⟨a,u,f⟩ ⟨b,v,g⟩ ⟨c,w,j'⟩ ⟨r,h⟩
  obtain ⟨p,q⟩ := (r.parts h).2 a b c
  obtain ⟨s,t⟩ := (r.vertical p).2
  exact ⟨Prod.ext (high_injective (u.symm.trans (p.trans v))) (f.symm.trans (s.trans g)),
    Prod.ext (high_injective (v.symm.trans (q.trans w))) (g.symm.trans (t.trans j'))⟩

/-!
## The weighted binary transfer

Divide the lower bounds for the two parts by their weights 1 and z.
The smaller ratio gives a common growth factor for the substitution.
-/

local notation "L" => capacity L3
local notation "C" => capacity C3

private def factor (z c l s : ℝ) :=
  min (27 * c * (1 + 6*s)) (9 * l^2 * (z + 2*s) / z)

private theorem residual_bound {z : ℝ} (hz : 0 < z) :
    factor z C L (sunflower 1 z) ≤ capacity R := by
  apply at_capacity C3_diag (P := fun c => factor z c L (sunflower 1 z) ≤ capacity R)
    (isClosed_le (by unfold factor; fun_prop) continuous_const)
  intro c hc
  apply at_capacity diag (P := fun l => factor z c l (sunflower 1 z) ≤ capacity R)
    (isClosed_le (by unfold factor; fun_prop) continuous_const)
  intro l hl
  apply at_sunflower hz (P := fun s => factor z c l s ≤ capacity R)
    (isClosed_le (by unfold factor; fun_prop) continuous_const)
  intro s hs
  have a := low hc hs
  have b := high hz hl hs
  have p : 0 ≤ factor z c l s := le_min a.1 (div_nonneg b.1 hz.le)
  apply cancel hz p
  intro i
  fin_cases i
  · change Supports space (weight z) (portion 0) (factor z c l s * 1)
    rw [mul_one]
    exact a.lower p (min_le_left ..)
  · exact b.lower (mul_nonneg p hz.le) ((le_div_iff₀ hz).mp (min_le_right ..))

theorem weighted {z : ℝ} (hz : 0 < z) :
    27 * C ^ 3 * (6 * sunflower 1 z + 1) ≤ L ^ 8 ∨
    9 * C ^ 2 * (1 + 2 * sunflower 1 z / z) ≤ L ^ 6 := by
  rcases min_le_iff.mp (residual_bound hz) with h | h
  · left
    convert! (mul_le_mul_of_nonneg_left h (sq_nonneg C)).trans outer using 1
    ring
  · right
    apply (mul_le_mul_iff_left₀ (pow_pos L_pos 2)).mp
    convert! (mul_le_mul_of_nonneg_left h (sq_nonneg C)).trans outer using 1
    · field_simp
    · ring

theorem weighted_root {z : ℝ} (hz : 0 < z) :
    min ((27 * C ^ 3 * (6 * sunflower 1 z + 1)) ^ (8⁻¹ : ℝ))
        ((9 * C ^ 2 * (1 + 2 * sunflower 1 z / z)) ^ (6⁻¹ : ℝ)) ≤ L := by
  have h := C_pos
  have s := hz.trans_le (sunflower_ge hz)
  rcases weighted hz with u|u
  · apply min_le_of_left_le
    apply le_of_pow_le_pow_left₀ (by decide : (8 : ℕ) ≠ 0) L_pos.le
    rw [show (8 : ℝ) = (↑(8 : ℕ) : ℝ) by norm_num,
      Real.rpow_inv_natCast_pow (by positivity) (by decide)]
    exact u
  · apply min_le_of_right_le
    apply le_of_pow_le_pow_left₀ (by decide : (6 : ℕ) ≠ 0) L_pos.le
    rw [show (6 : ℝ) = (↑(6 : ℕ) : ℝ) by norm_num,
      Real.rpow_inv_natCast_pow (by positivity) (by decide)]
    exact u

end Shannon.Lev
