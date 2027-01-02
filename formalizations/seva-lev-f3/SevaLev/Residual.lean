module

public import SevaLev.Substitution

/-!
# Residual capacity and cancellation

Each residual word carries two sum coordinates, giving a factor C².
For the reverse estimate we repeatedly adjoin a fresh residual letter
to the same binary alphabet. After m repetitions we can discard the
binary word at a cost independent of m.
-/

@[expose] public section
noncomputable section
namespace Shannon.Lev

lemma C_pos : 0 < capacity C3 := one_pos.trans_le (one_le_capacity C3_diag)
lemma L_pos : 0 < capacity L3 := one_pos.trans_le (one_le_capacity diag)
lemma R_pos : 0 < capacity R := one_pos.trans_le (one_le_capacity R_diag)

variable {α : Type} [Fintype α] {H : Weak α} {u : α → ℝ} {m : ℕ} {r z : ℝ}

def cube (H : Weak α) (m : ℕ) : Weak (Fin m → α) :=
  fun x y z => ∀ i, H (x i) (y i) (z i)

/-- Flatten a code over words to bound its rate by a power of the base capacity. -/
lemma cube_bound (d : ∀ x, H x x x) (hu : ∀ x, 0 ≤ u x)
    (hp : 0 < weightedCapacity H u)
    (h : WeightedRate (cube H m) (fun x => ∏ i, u (x i)) r) :
    r ≤ weightedCapacity H u ^ m := by
  apply h.bound (pow_pos hp m)
  intro T _ b
  have code : IsCode H (fun i (t : T × Fin m) => b.word i t.1 t.2) :=
    fun i j k h => b.code i j k fun t a => h (t,a)
  simpa only [mass, Fintype.prod_prod_type, Fintype.card_prod, Fintype.card_fin,
    pow_mul, Nat.mul_comm (Fintype.card T)] using mass_bound d hu code

/-- Attach an arbitrary residual code to the pair of sum symbols. -/
theorem outer : capacity C3 ^ 2 * capacity R ≤ capacity L3 ^ 8 := by
  apply at_capacity C3_diag (P := fun c => c ^ 2 * capacity R ≤ capacity L3 ^ 8)
    (isClosed_le (by fun_prop) continuous_const)
  intro c hc
  apply at_capacity R_diag (P := fun r => c ^ 2 * r ≤ capacity L3 ^ 8)
    (isClosed_le (by fun_prop) continuous_const)
  intro r hr
  rw [mul_comm, ← unit_weights L3]
  refine cube_bound diag (fun _ => zero_le_one) (by rw [unit_weights]; exact L_pos)
    (Supports.uniform hc.pair (P := fun s y => ∃ x, y = block s x) ?_ (fun _ _ _ => trivial) ?_ hr.1)
  · exact fun s => hr.embed (block s) (fun x _ => ⟨x,rfl⟩)
      (fun _ _ _ _ _ _ h => (block_read h).2 rfl) (fun _ _ => by simp)
  · rintro i j k _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ ⟨z,rfl⟩ h
    exact (block_read h).1

def space : Weak (Residue × Fin 2) := fun x y z => R x.1 y.1 z.1 ∧ S2 x.2 y.2 z.2

def weight (z : ℝ) (x : Residue × Fin 2) := ![1,z] x.2
def portion (b : Fin 2) (x : Residue × Fin 2) := part x = b

private abbrev Layer (m : ℕ) := (Fin m → Residue) × Fin 2
private def layer (m : ℕ) : Weak (Layer m) :=
  fun x y z => cube R m x.1 y.1 z.1 ∧ S2 x.2 y.2 z.2

private def peel (x : Layer (m+1)) : Layer m := (Fin.tail x.1, part (x.1 0, x.2))

private lemma iterate (hr : 0 ≤ r)
    (h : ∀ b, Supports space (weight z) (portion b) (r * ![1,z] b)) (m : ℕ) :
    WeightedRate (layer m) (fun x => ![1,z] x.2) (r^m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact Supports.point (x := (0,0)) trivial zero_le_one rfl
  | succ m ih =>
    rw [pow_succ']
    refine Supports.substitute (ih.scale hr) (P := fun i x => peel x = i) ?_ (fun _ _ _ => trivial) ?_
    · intro i
      refine (h i.2).embed (fun x => (Fin.cons x.1 i.1, x.2)) ?_ ?_ (fun _ _ => rfl)
      · intro x hx
        simp [peel, show part x = i.2 from hx]
      · exact fun _ _ _ _ _ _ e => ⟨by simpa using e.1 0, e.2⟩
    · rintro _ _ _ x y w rfl rfl rfl e
      exact ⟨fun i => e.1 i.succ, ((e.1 0).parts e.2).1⟩

/-- Split a code by its binary word. Each fiber is an ordinary R-code. -/
private lemma layer_bound (hz : 0 < z) (m : ℕ)
    (h : WeightedRate (layer m) (fun x => ![1,z] x.2) (r^m)) :
    r^m ≤ (1+z) * capacity R ^ m := by
  classical
  apply h.bound (mul_pos (by positivity) (pow_pos R_pos m))
  intro T _ b
  let v (i : b.ι) (t : T) := (b.word i t).2
  let u := ![(1 : ℝ),z]
  have eq : (1+z) ^ Fintype.card T = ∑ a : T → Fin 2, ∏ t, u (a t) := by
    simp [all_words, Fin.sum_univ_two, u]
  rw [mul_pow, eq, Finset.sum_mul, mass, ← Fintype.sum_fiberwise v]
  apply Finset.sum_le_sum
  intro a _
  let I := {i // v i = a}
  have code : IsCode R (fun (i : I) (t : T × Fin m) => (b.word i.val t.1).1 t.2) := by
    intro i j k h
    have e := b.code i.val j.val k.val fun t => ⟨fun l => h (t,l), by
      change S2 (v i t) (v j t) (v k t)
      rw [i.property, j.property, k.property]
      exact S2_diag _⟩
    exact ⟨Subtype.ext e.1, Subtype.ext e.2⟩
  have size : (Fintype.card I : ℝ) ≤ (capacity R ^ m) ^ Fintype.card T := by
    simpa [mass, unit_weights, ← pow_mul, Nat.mul_comm m] using
      mass_bound R_diag (fun _ => zero_le_one) code
  change (∑ i : I, ∏ t, u (v i.val t)) ≤ _
  simp only [fun i : I => i.property, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left size (Finset.prod_nonneg fun _ _ => bin_nonneg hz _)

/-- Reusing the binary word makes its total weight negligible after taking roots. -/
theorem cancel (hz : 0 < z) (hr : 0 ≤ r)
    (h : ∀ b, Supports space (weight z) (portion b) (r * ![1,z] b)) : r ≤ capacity R :=
  remove_factor R_pos fun m => layer_bound hz m (iterate hr h m)

end Shannon.Lev
