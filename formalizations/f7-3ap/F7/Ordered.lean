module

public import Shannon.TensorLaws
public import F7.Progressions

/-!
# Adding two ordered blocks

The two blocks have labels false and true. In any progression with its
midpoint in the first block, the endpoints must also belong to that
block. In a power, labels with a fixed number of false entries therefore
form a code. One of the n+1 layers carries at least the average weight.
-/

@[expose] public section
noncomputable section
namespace Shannon.Seven
open Tensor Finset Filter Topology

def binary (u v : ℝ) (hu : 0 < u) : Graph :=
  ⟨⟨Bool, fun a b c => b = false → a = false ∧ c = false,
    fun _ h => ⟨h, h⟩, fun i => (if i then v else u).toNNReal⟩,
    false, Real.toNNReal_pos.mpr hu⟩

private def zeros {n : ℕ} (w : Fin n → Bool) := univ.filter (fun i => w i = false)

private def layer {n : ℕ} (w : Fin n → Bool) : Fin (n + 1) :=
  ⟨(zeros w).card, Nat.lt_succ_of_le (by simpa [zeros] using card_filter_le univ (fun i => w i = false))⟩

private lemma layer_eq {n : ℕ} {j : Fin (n+1)} {x y : Fin n → Bool}
    (hx : layer x = j) (hy : layer y = j) (h : ∀ i, y i = false → x i = false) : y = x := by
  have eq : zeros y = zeros x := eq_of_subset_of_card_le
    (fun i hi => mem_filter.mpr ⟨mem_univ _, h i (mem_filter.mp hi).2⟩) (congrArg Fin.val (hx.trans hy.symm)).le
  funext i
  have hh := SetLike.ext_iff.mp eq i
  simp [zeros] at hh
  exact Bool.eq_iff_iff.mpr (by simpa using hh)

variable {T : Graph} (V : Global T)

lemma binary_value {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u + v ≤ V.val (binary u v hu) := by
  let g := binary u v hu
  have bound (n : ℕ) (hn : 0 < n) :
      (u + v) ^ n ≤ (n + 1 : ℝ) * V.val g ^ n := by
    let mass (b : Bool) : ℝ := (if b then v else u).toNNReal
    have line (j : Fin (n+1)) :
        ∑ w : {w : Fin n → Bool // layer w = j}, ∏ i, mass (w.val i) ≤ V.val g ^ n := by
      refine V.code_bound g hn (fun (w : {w : Fin n → Bool // layer w = j}) i => w.val i) ?_
      intro x y z h
      exact ⟨Subtype.ext (layer_eq x.property y.property (fun i hi => (h i hi).1)).symm,
        Subtype.ext (layer_eq z.property y.property (fun i hi => (h i hi).2))⟩
    have h := sum_le_sum (s := univ) (fun j _ => line j)
    rw [Fintype.sum_fiberwise (@layer n) (fun w => ∏ i, mass (w i)),
      ← Fintype.prod_sum (fun _ b => mass b)] at h
    simpa [mass, Fintype.sum_bool, max_eq_left hu.le,
      max_eq_left hv.le, add_comm v u] using h
  by_contra! he
  have hp := V.pos g
  have hr := (one_lt_div hp).mpr he
  have t := (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).add
    (tendsto_pow_const_div_const_pow_of_one_lt 0 hr)
  obtain ⟨n, hn, hs⟩ := ((eventually_gt_atTop 0).and
    (t.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) + 0 < 1)))).exists
  simp only [pow_one, pow_zero, ← add_div] at hs
  rw [div_lt_one (by positivity), div_pow, lt_div_iff₀ (by positivity)] at hs
  exact hs.not_ge (bound n hn)

/-- An ordered sum permits arbitrary crossings when the midpoint is on the right. -/
lemma ordered_sum (a b c : Graph) (f : a.val.Letter → c.val.Letter)
    (g : b.val.Letter → c.val.Letter)
    (hf : ∀ x y z, c.val.H (f x) (f y) (f z) → a.val.H x y z)
    (hg : ∀ x y z, c.val.H (g x) (g y) (g z) → b.val.H x y z)
    (wf : ∀ x, c.val.mass (f x) = a.val.mass x)
    (wg : ∀ x, c.val.mass (g x) = b.val.mass x)
    (l : ∀ x y z, ¬ c.val.H (g x) (f y) (f z))
    (r : ∀ x y z, ¬ c.val.H (f x) (f y) (g z))
    (both : ∀ x y z, ¬ c.val.H (g x) (f y) (g z)) :
    V.val a + V.val b ≤ V.val c := by
  let B (i : Bool) := cond i b a
  let m : ∀ i : Bool, (B i).val.Letter → c.val.Letter
    | false => f
    | true => g
  refine (binary_value V (V.pos a) (V.pos b)).trans ?_
  refine V.quotient c _ B ⟨m, ?_, ?_, ?_⟩ ?_
  · intro i j k x y z h hj
    change j = false at hj
    subst j
    cases i <;> cases k
    · exact ⟨rfl, rfl⟩
    · exact (r _ _ _ h).elim
    · exact (l _ _ _ h).elim
    · exact (both _ _ _ h).elim
  · intro i
    cases i
    · exact hf
    · exact hg
  · intro i
    cases i
    · exact wf
    · exact wg
  · intro i
    change Bool at i
    cases i
    · exact (Real.coe_toNNReal _ (V.pos a).le).le
    · exact (Real.coe_toNNReal _ (V.pos b).le).le

end Shannon.Seven
