module

public import Shannon.Thinning
public import Shannon.OrbitSplit

@[expose] public section

/-!
# Pricing points with finitely many outside axes

Split by the number of remaining axes. Points on which a row does
nothing form a union of components and may be charged at the old
rate. The doubled letter is independent, and the singleton letter
has strictly fewer outside axes.
-/

noncomputable section
namespace Shannon.Layer.Active.Chart
open Tensor Target Flags
open scoped Classical BigOperators

variable {E β : Type} [AddCommGroup E] [Module F E] [Finite E] {G : Model β} {L : β → Flag E}
  {s : Finset β} {K : Space E} {n : ℕ} {C : Chart E β} {w : β → ℝ} {V : Global cap} {z : ℕ → ℝ}

omit [Finite E] in
/-- Price each possible outside count separately. Different counts
cannot occur in one proper triple, even after applying the selector. -/
lemma Fits.aggregate {γ : Type} [Fintype γ] {χ : γ → Space E → Prop}
    (h : C.Fits G L s K) (v : Chart.Distinct G L s) (g : Symm G)
    (hw : ∀ i, 0 ≤ w i)
    (pay : ∀ t ⊆ s, ∀ r, C.Count t K r → LocalValue V G L t w χ (z r)) :
    ∑ i ∈ s, z (C.outside K i).card * w i ≤
      𝔼 a, cost V G w (keep L s fun X => χ a X.2) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · rw [Finset.sum_empty]; exact mean_nonneg _ fun _ => cost_nonneg _ _ _ _
  let r := (C.outside K i).card
  let p (j : β) := (C.outside K j).card = r
  let X := s.filter p
  let Y := s.filter fun j => ¬ p j
  have dx : X ⊆ s := Finset.filter_subset _ _
  have dy : Y ⊂ s := ⟨Finset.filter_subset _ _, fun e => (Finset.mem_filter.mp (e hi)).2 rfl⟩
  have ax : ∑ j ∈ X, z (C.outside K j).card * w j ≤
      𝔼 a, cost V G w (keep L X fun U => χ a U.2) := by
    have c : C.Count X K r := fun _ hj => (Finset.mem_filter.mp hj).2
    refine le_trans ?_ (pay _ dx r c)
    rw [Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun j hj => by rw [c hj])
  have ay := ih _ dy (h.sub dy.1) (v.sub dy.1) (fun t ht => pay _ (ht.trans dy.1))
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  refine (add_le_add ax ay).trans ?_
  rw [← Finset.expect_add_distrib]
  refine mean_le fun a => sum_cost V hw (Finset.filter_subset_filter _ dx)
    (Finset.filter_subset_filter _ dy.1) g ?_ ?_
  · intro j k l hj hk hl e
    obtain ⟨hj, _⟩ := kept.mp hj
    obtain ⟨hk, _⟩ := kept.mp hk
    obtain ⟨hl, _⟩ := kept.mp hl
    exact (Finset.mem_filter.mp hl).2 ((h.equal_count v g (dy.1 hl) (dx hj) (dx hk)
      (g.rot (g.rot e))).trans (Finset.mem_filter.mp hj).2)
  · intro j k l hj hk hl e
    obtain ⟨hj, _⟩ := kept.mp hj
    obtain ⟨hk, _⟩ := kept.mp hk
    obtain ⟨hl, _⟩ := kept.mp hl
    exact (Finset.mem_filter.mp hj).2 ((h.equal_count v g (dy.1 hj) (dx hl) (dy.1 hk)
      (g.swap (g.rot (g.rot e)))).trans (Finset.mem_filter.mp hl).2)

def less (z : ℕ → ℝ) (n j : ℕ) := if j < n then z j else 0

def countAfter (C : Chart E β) (K : Space E) (a : Form E) (i : β) :=
  (C.outside (K ⊓ a.ker) i).card

def retry (C : Chart E β) (K : Space E) (L : β → Flag E) (s : Finset β)
    (n : ℕ) (a : Form E) :=
  (keep L s (missed a)).filter fun i => C.countAfter K a i = n

def fewer (C : Chart E β) (K : Space E) (L : β → Flag E) (s : Finset β)
    (n : ℕ) (a : Form E) :=
  (keep L s (missed a)).filter fun i => C.countAfter K a i < n

lemma Fits.parts (h : C.Fits G L s K) (f : System 0 G L s) (g : Symm G)
    (hw : ∀ i, 0 ≤ w i) (c : C.Count s K n) (a : Form E) :
    S V (cost V G w (keep L s (active a))) (cost V G w (C.fewer K L s n a)) +
      cost V G w (C.retry K L s n a) ≤ cost V G w s := by
  let X := keep L s (active a)
  let Y := C.fewer K L s n a
  let R := C.retry K L s n a
  let U := keep L s (missed a)
  have dx : X ⊆ s := subset _ _ _
  have du : U ⊆ s := subset _ _ _
  have dy : Y ⊆ U := Finset.filter_subset _ _
  have dr : R ⊆ U := Finset.filter_subset _ _
  have hu := (h.sub du).miss (a := a) (fun _ hi => (kept.mp hi).2)
  have step {i j k} (hi : i ∈ R) (hj : j ∈ s) (hk : k ∈ s) (e : G.H i j k) :
      j ∈ U := kept.mpr ⟨hj, h.stationary f (du (dr hi)) hj hk e
        (kept.mp (dr hi)).2 ((Finset.mem_filter.mp hi).2.trans (c (du (dr hi))).symm)⟩
  have no {i j k} (hi : i ∈ R) (hj : j ∈ X ∪ Y) (hk : k ∈ s) (e : G.H i j k) : False := by
    have mem : X ∪ Y ⊆ s := Finset.union_subset dx (dy.trans du)
    have m := step hi (mem hj) hk e
    rcases Finset.mem_union.mp hj with x | y
    · exact (kept.mp m).2 (kept.mp x).2
    have r := hu.same (f.sub du) g (dr hi) m
      (step hi hk (mem hj) (g.swap (g.rot (g.rot e)))) e
    exact (ne_of_lt (Finset.mem_filter.mp y).2)
      (r.symm.trans (Finset.mem_filter.mp hi).2)
  have sub : X ∪ Y ⊆ s := Finset.union_subset dx (dy.trans du)
  refine (add_le_add (ordered_cost V hw Finset.subset_union_left Finset.subset_union_right
    g ?_) le_rfl).trans (sum_cost V hw sub (dr.trans du) g ?_ ?_)
  · intro i j k hi hj hk e
    exact (kept.mp (dy hj)).2 (points_cut f (dx hk) (du (dy hi)) (du (dy hj))
      (g.rot (g.rot e)) (kept.mp hk).2 (kept.mp (dy hi)).2)
  · exact fun _ _ _ hi hj hk e => no hk hi (sub hj) (g.rot (g.rot e))
  · exact fun _ _ _ hi hj hk e => no hi hk (du (dr hj)) (g.swap (g.rot (g.rot e)))

lemma Fits.amount (h : C.Fits G L s K) (f : System 0 G L s)
    (c : C.Count s K n) (w : β → ℝ) (z : ℕ → ℝ) :
    (𝔼 a, ∑ i ∈ keep L s (missed a), z (C.countAfter K a i) * w i) =
      1 / 2 * bin n z * ∑ i ∈ s, w i := by
  simp only [keep, Finset.sum_filter]
  rw [Finset.expect_sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e := h.thin hi z
  rw [c hi, prob_miss (f.dims hi).2.2] at e
  norm_num at e
  rw [← e, Finset.expect_mul]
  exact mean_eq fun a => by by_cases p : hit a (L i).2 <;> simp [missed, ind, p, countAfter]

lemma Fits.retry_mean (h : C.Fits G L s K) (f : System 0 G L s)
    (c : C.Count s K n) (w : β → ℝ) :
    (𝔼 a, ∑ i ∈ C.retry K L s n a, w i) = 1 / 2 ^ (n + 1) * ∑ i ∈ s, w i := by
  have eq := h.amount f c w (fun i => ind (i = n))
  rw [bin.top, show (1 : ℝ) / 2 * (1 / 2 ^ n) = 1 / 2 ^ (n + 1) by rw [pow_succ]; ring] at eq
  simpa only [retry, Finset.sum_filter, ind, ite_mul, one_mul, zero_mul] using eq

lemma Fits.fewer_mean (h : C.Fits G L s K) (f : System 0 G L s) (g : Symm G)
    (hw : ∀ i, 0 ≤ w i) (c : C.Count s K n)
    (pay : ∀ a t, t ⊆ C.fewer K L s n a → ∀ r < n, C.Count t (K ⊓ a.ker) r →
      z r * (∑ i ∈ t, w i) ≤ cost V G w t) :
    1 / 2 * bin n (less z n) * (∑ i ∈ s, w i) ≤ 𝔼 a, cost V G w (C.fewer K L s n a) := by
  rw [← h.amount f c w (less z n)]
  refine mean_le fun a => ?_
  let t := C.fewer K L s n a
  have dt : t ⊆ s := (Finset.filter_subset _ _).trans (subset _ _ _)
  have u := (h.sub dt).miss (a := a) (fun _ hi => (kept.mp (Finset.mem_filter.mp hi).1).2)
  have eq : ∑ i ∈ keep L s (missed a), less z n (C.countAfter K a i) * w i =
      ∑ i ∈ t, z (C.outside (K ⊓ a.ker) i).card * w i := by
    conv => rhs; unfold t fewer; rw [Finset.sum_filter]
    simp only [less, ite_mul, zero_mul]
    rfl
  rw [eq]
  have value : ∀ b ⊆ t, ∀ r, C.Count b (K ⊓ a.ker) r →
      LocalValue V G L b w (fun (_ : Unit) _ => True) (z r) := by
    intro b hb r hr
    simp only [LocalValue, keep, Finset.filter_true, Fintype.expect_const]
    rcases b.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · rw [Finset.sum_empty, mul_zero]; exact cost_nonneg _ _ _ _
    exact pay _ _ hb _ ((hr hi) ▸ (Finset.mem_filter.mp (hb hi)).2) hr
  simpa [keep] using u.aggregate (distinct (f.sub dt)) g hw value

/-- A lower bound for a row, including the possibility of retrying. -/
lemma Fits.row (h : C.Fits G L s K) (f : System 0 G L s) (g : Symm G)
    (hw : ∀ i, 0 ≤ w i) (c : C.Count s K n) {q : ℝ}
    (pay : ∀ a t, t ⊆ C.fewer K L s n a → ∀ r < n, C.Count t (K ⊓ a.ker) r →
      z r * (∑ i ∈ t, w i) ≤ cost V G w t)
    (back : ∀ t ⊆ s, q * (∑ i ∈ t, w i) ≤ cost V G w t) :
    (S V 1 (bin n (less z n)) / 2 + q * (1 / 2 ^ (n + 1))) * (∑ i ∈ s, w i) ≤ cost V G w s := by
  let u := ∑ i ∈ s, w i
  let W (a : Form E) : Fin 2 → ℝ :=
    ![cost V G w (keep L s (active a)), cost V G w (C.fewer K L s n a)]
  have hw' (a i) : 0 ≤ W a i := by fin_cases i <;> exact cost_nonneg _ _ _ _
  have price : S V 1 (bin n (less z n)) / 2 * u ≤ 𝔼 a, ordered.price V (W a) := by
    rw [div_mul_eq_mul_div, mul_comm, mul_div_right_comm, S, ← ordered.scale V _
      (div_nonneg (Finset.sum_nonneg fun _ _ => hw _) (by norm_num : (0 : ℝ) ≤ 2))]
    refine (ordered.mono V (fun _ => mean_nonneg _ (fun _ => hw' _ _)) ?_).trans
      (price_mean V ordered W hw')
    intro i
    fin_cases i
    · change u / 2 * 1 ≤ 𝔼 a, cost V G w (keep L s (active a))
      have e : (𝔼 a, ∑ i ∈ keep L s (active a), w i) = 1 / 2 * u := by
        apply mass_mean w L s active
        intro i hi; unfold active
        rw [prob_hit (f.dims hi).2.2]; norm_num
      exact le_trans (by rw [e]; exact le_of_eq (by ring)) (mean_le fun a => f.active_free V hw a)
    · change u / 2 * bin n (less z n) ≤ _
      exact le_trans (by unfold u; exact le_of_eq (by ring)) (h.fewer_mean f g hw c pay)
  have rerun : q * (1 / 2 ^ (n + 1)) * u ≤ 𝔼 a, cost V G w (C.retry K L s n a) := by
    change _ * (∑ i ∈ s, w i) ≤ _
    rw [mul_assoc, ← h.retry_mean f c w, Finset.mul_expect]
    exact mean_le fun a => back _ ((Finset.filter_subset _ _).trans (subset _ _ _))
  rw [add_mul]
  refine (add_le_add price rerun).trans ?_
  rw [← Finset.expect_add_distrib]
  exact (mean_le fun a => h.parts f g hw c a).trans (Fintype.expect_const _).le

theorem Fits.points (h : C.Fits G L s K) (f : System 0 G L s) (g : Symm G)
    (hw : ∀ i, 0 ≤ w i) (c : C.Count s K n)
    (hz : ∀ r, den r * z r ≤ S V 1 (bin r (less z r)) / 2 ∨ r = 2 ∧ z r ≤ Orbit.value V) :
    z n * (∑ i ∈ s, w i) ≤ cost V G w s := by
  induction n using Nat.strong_induction_on generalizing K s with
  | h n ih =>
  rcases hz n with cut | ⟨rfl, b⟩
  case inr =>
    exact (mul_le_mul_of_nonneg_right b (Finset.sum_nonneg fun _ _ => hw _)).trans
      (h.orbit f g hw c)
  induction s using Finset.strongInductionOn with
  | _ s isub =>
  by_contra! bad
  let u := ∑ i ∈ s, w i
  have hu : 0 < u := by
    have e : 0 ≤ u := Finset.sum_nonneg fun i _ => hw i
    rcases e.eq_or_lt with e | e
    · change _ < _ * u at bad
      rw [← e, mul_zero] at bad
      exact (not_lt.mpr (cost_nonneg _ _ _ _) bad).elim
    exact e
  let q := cost V G w s / u
  have eq : q * u = cost V G w s := div_mul_cancel₀ _ hu.ne'
  have low : q < z n := (div_lt_iff₀ hu).mpr bad
  have back (t : Finset β) (ht : t ⊆ s) : q * (∑ i ∈ t, w i) ≤ cost V G w t := by
    rcases ht.eq_or_ssubset with rfl | ht
    · exact eq.le
    exact (mul_le_mul_of_nonneg_right low.le (Finset.sum_nonneg fun _ _ => hw _)).trans
      (isub t ht (h.sub ht.1) (f.sub ht.1) (c.sub ht.1))
  have row := h.row f g hw c (z := z) (V := V) (fun a t ht r hr cr => by
    have sub : t ⊆ keep L s (missed a) := ht.trans (Finset.filter_subset _ _)
    have sub' := sub.trans (subset _ _ _)
    exact ih r hr ((h.sub sub').miss (fun _ hi => (kept.mp (sub hi)).2)) (f.sub sub') cr) back
  rw [← eq] at row
  have e := le_of_mul_le_mul_right row hu
  have bad' := lt_of_lt_of_le (mul_lt_mul_of_pos_left low (den_pos n)) cut
  unfold den at bad'
  linarith only [e, bad']

end Shannon.Layer.Active.Chart
