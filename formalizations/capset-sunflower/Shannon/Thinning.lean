module

public import Shannon.Outside

@[expose] public section

/-!
# Surviving outside axes

For a fixed flag and a row that misses its upper, the outside axes
survive as independent fair coins. Adding the dual coordinate to a
row toggles precisely one of these tests.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Target Flags
open scoped Classical BigOperators

def bin : ℕ → (ℕ → ℝ) → ℝ
  | 0, z => z 0
  | n + 1, z => (bin n z + bin n (fun i => z (i + 1))) / 2

namespace bin

lemma congr {n : ℕ} {x y : ℕ → ℝ} (h : ∀ i ≤ n, x i = y i) : bin n x = bin n y := by
  induction n generalizing x y with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    rw [bin, bin, ih (x := x) (y := y) (fun i hi => h i (by omega)),
      ih (x := fun i => x (i + 1)) (y := fun i => y (i + 1)) (fun i hi => h (i + 1) (by omega))]

lemma top (n : ℕ) : bin n (fun i => ind (i = n)) = 1 / 2 ^ n := by
  have no (n : ℕ) : bin n (fun _ => 0) = 0 := by
    induction n <;> simp [bin, *]
  induction n with
  | zero => simp [bin, ind]
  | succ n ih =>
    rw [bin, congr (y := fun _ => 0) (fun i hi => by simp [ind, show i ≠ n + 1 by omega]), no]
    simp only [Nat.succ.injEq, ih, zero_add, pow_succ, div_mul_eq_div_div]

end bin

namespace Chart
variable {E β : Type} [AddCommGroup E] [Module F E] [Finite E] {G : Model β}
  {L : β → Flag E} {s : Finset β} {K : Space E} {a : Form E} {n d : ℕ} {C : Chart E β}

omit [Finite E] in
private lemma add_invariant {D : Space E} {p : Form E} (hp : D ≤ p.ker) (a : Form E) :
    hit (a + p) D ↔ hit a D := by
  simp only [hit_iff, LinearMap.add_apply]
  exact exists_congr fun x => and_congr_right fun hx => by rw [show p x = 0 from hp hx, add_zero]

omit [Finite E] in
private lemma survives {i : β} {j : C.I} {x y : E} (hx : x ∈ K) (hy : y ∈ C.U i)
    (e : x + y = C.e j) (ha : ¬hit a (K ⊓ C.U i)) :
    C.e j ∈ K ⊓ a.ker ⊔ C.U i ↔ a x = 0 := by
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, f⟩ := Submodule.mem_sup.mp h
    have r : x + u ∈ K ⊓ C.U i := by
      have p : x + u = y + v := by
        calc
          _ = x + y + (y + u) := by rw [add_assoc, ← add_assoc y, double, zero_add]
          _ = u + v + (y + u) := by rw [e, f]
          _ = y + v := by rw [show u + v + (y + u) = y + v + (u + u) by abel, double, add_zero]
      exact Submodule.mem_inf.mpr ⟨K.add_mem hx hu.1, p ▸ (C.U i).add_mem hy hv⟩
    have t : a (x + u) = 0 := miss ha r
    rwa [map_add, show a u = 0 from hu.2, add_zero] at t
  · exact fun t => Submodule.mem_sup.mpr ⟨x, Submodule.mem_inf.mpr ⟨hx, t⟩, y, hy, e⟩

private lemma thin {i : β} (J : Finset C.I) (sub : J ⊆ C.outside K i) (z : ℕ → ℝ) :
    (𝔼 a : Form E, ind (¬hit a (K ⊓ C.U i)) *
      z (J.filter fun j => C.e j ∈ K ⊓ a.ker ⊔ C.U i).card) =
      (𝔼 a : Form E, ind (¬hit a (K ⊓ C.U i))) * bin J.card z := by
  induction J using Finset.induction_on generalizing z with
  | empty => simp [bin, ← Finset.expect_mul]
  | @insert j J hj ih =>
    have sub' : J ⊆ C.outside K i := (Finset.subset_insert _ _).trans sub
    obtain ⟨pj, nj, sj⟩ := Finset.mem_filter.mp (sub (Finset.mem_insert_self _ _))
    let D := K ⊓ C.U i
    let P (a : Form E) (l : C.I) := C.e l ∈ K ⊓ a.ker ⊔ C.U i
    let f (a : Form E) := ind (¬hit a D) * z ((insert j J).filter (P a)).card
    have hd : D ≤ (C.p j).ker := inf_le_right.trans (C.zero i j pj nj)
    have eq (a : Form E) : f a + f (a + C.p j) =
        ind (¬hit a D) * z (J.filter (P a)).card +
        ind (¬hit a D) * z ((J.filter (P a)).card + 1) := by
      unfold f
      rw [add_invariant hd]
      by_cases ha : hit a D
      · simp [ind, ha]
      have ha' := (add_invariant hd a).not.mpr ha
      have flip (k : C.I) (hk : k ∈ C.outside K i) :
          P (a + C.p j) k ↔ if j = k then ¬P a k else P a k := by
        obtain ⟨pk, nk, sk⟩ := Finset.mem_filter.mp hk
        obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.mp sk
        have px : C.p j x = if j = k then 1 else 0 := by
          have t := C.dual j pj k pk
          rw [← e, map_add, show C.p j y = 0 from C.zero i j pj nj hy, add_zero] at t
          exact t
        unfold P
        rw [survives hx hy e ha', survives hx hy e ha, LinearMap.add_apply, px]
        split
        · exact (by decide : ∀ r : F, r + 1 = 0 ↔ r ≠ 0) _
        · rw [add_zero]
      have same : J.filter (P (a + C.p j)) = J.filter (P a) := by
        exact Finset.filter_congr fun k hk => by
          rw [flip k (sub' hk), ite_eq_right (show j ≠ k from fun e => hj (e ▸ hk))]
      have opp : P (a + C.p j) j ↔ ¬P a j := by
        rw [flip j (sub (Finset.mem_insert_self _ _)), ite_eq_left rfl]
      rw [Finset.filter_insert, Finset.filter_insert, same]
      have nmem : j ∉ J.filter (P a) := fun e => hj (Finset.mem_filter.mp e).1
      by_cases q : P a j <;> simp [opp, q, nmem, add_comm]
    have avg : (𝔼 a, f (a + C.p j)) = 𝔼 a, f a :=
      Fintype.expect_equiv (Equiv.addRight (C.p j)) _ _ fun _ => rfl
    have he := mean_eq eq
    rw [Finset.expect_add_distrib, avg, Finset.expect_add_distrib, ih sub' z,
      ih sub' (fun k => z (k + 1))] at he
    rw [Finset.card_insert_of_notMem hj, bin]
    change (𝔼 a, f a) = _
    linarith only [he]

lemma Fits.thin (h : C.Fits G L s K) {i} (hi : i ∈ s) (z : ℕ → ℝ) :
    (𝔼 a : Form E, ind (¬hit a (L i).2) * z (C.outside (K ⊓ a.ker) i).card) =
      (𝔼 a : Form E, ind (¬hit a (L i).2)) * bin (C.outside K i).card z := by
  have eq (a : Form E) : C.outside (K ⊓ a.ker) i =
      (C.outside K i).filter fun j => C.e j ∈ K ⊓ a.ker ⊔ C.U i := by
    ext j
    rw [Finset.mem_filter]
    exact ⟨fun p => ⟨C.outside_sub K a i p, (Finset.mem_filter.mp p).2.2⟩, fun ⟨p, q⟩ =>
      Finset.mem_filter.mpr ((Finset.mem_filter.mp p).imp_right fun v => ⟨v.1, q⟩)⟩
  simp_rw [eq, h.upper hi]
  exact Chart.thin _ (Finset.Subset.refl _) _

end Chart
end Shannon.Layer.Active
