module

public import Shannon.ChainAverage

@[expose] public section

/-!
# The price along a chain of ranks

On a hit, a binary space moves with both lowers until the separating
row. On a miss at that row it becomes a mark. Subsequent hits preserve
the equality needed by the marked estimate. The only discounted piece
is the missed upper at the separating row.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r : ℕ} {g : ℝ}


def reserve (D : ℝ) (d : ℕ) := D/(1-dyad (d+1))

def loss (V : Global cap) (D : ℝ) (j : ℕ) :=
  dyad (j+4) * (reserve D (j+3) - (1-2*dyad (j+4))*reserve (slope V/2) (j+3))

/-- A finite prefix has an extra chance to reach the delayed class. -/
def credit (V : Global cap) (D : ℝ) (j d : ℕ) :=
  reserve D d - loss V D j + 2 * dyad (d+1) * (dyad (j+4) * reserve (slope V/2) (j+3))

lemma divisor (d : ℕ) : 0 < 1-dyad (d+1) := den_pos d

lemma reserve_ge {D : ℝ} (hD : 0 ≤ D) (d : ℕ) : D ≤ reserve D d :=
  (le_div_iff₀ (divisor d)).mpr (mul_le_of_le_one_right hD (sub_le_self _ (dyad_pos _).le))

lemma reserve_zero (j : ℕ) (g : ℝ) : reserve ((1-dyad (j+1))*g) j = g := by
  rw [reserve,mul_comm,mul_div_cancel_right₀ _ (divisor _).ne']

lemma ordinary (D : ℝ) (d : ℕ) :
    evolve (d+1) (reserve D d) (reserve D (d+1)) = reserve D (d+1) := by
  have h₁ : (1-dyad (d+1)) * reserve D d = D := mul_div_cancel₀ _ (divisor _).ne'
  have h₂ : (1-dyad (d+1+1)) * reserve D (d+1) = D := mul_div_cancel₀ _ (divisor _).ne'
  rw [evolve,h₁]
  linarith only [h₂]

lemma credit_le (V : Global cap) {D : ℝ} (hD : 0 ≤ D) (j d : ℕ) :
    D - loss V D j ≤ credit V D j d :=
  le_trans (sub_le_sub (reserve_ge hD d) le_rfl) (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (dyad_pos _).le) (mul_nonneg (dyad_pos _).le
      (div_nonneg (div_nonneg (slope_nonneg V) (by norm_num)) (divisor _).le))))

lemma delayed (V : Global cap) (D : ℝ) (j : ℕ) :
    evolve (j+3) (reserve D (j+2)) ((slope V/2) / den (j+3)) =
      credit V D j (j+3) := by
  have h := ordinary D (j+2)
  rw [evolve] at h
  change evolve (j+3) _ (reserve (slope V/2) (j+3)) = _
  unfold evolve credit loss
  linarith only [h]

lemma carry (V : Global cap) {D : ℝ} (hD : 0 ≤ D) (j d : ℕ) (hd : j+3 ≤ d) :
    credit V D j (d+1) ≤ evolve (d+1) (credit V D j d) (reserve D (d+1)) := by
  have h := ordinary D d
  rw [evolve] at h
  have e : dyad (d+1) ≤ dyad (j+4) := by
    unfold dyad
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have a := mul_nonneg (dyad_pos (d+1)).le (dyad_pos (j+4)).le
  have b := mul_nonneg a (hD.trans (reserve_ge hD (j+3)))
  have w := mul_nonneg (mul_nonneg a (sub_nonneg.mpr e))
    (div_nonneg (div_nonneg (slope_nonneg V) (by norm_num : (0:ℝ) ≤ 2)) (divisor (j+3)).le)
  change 0 ≤ _ * reserve _ _ at w
  unfold credit loss evolve
  rw [dyad_succ (d+1)] at h ⊢
  linarith only [h,b,w]

variable {k : ℕ}

structure Input (E : Type) [AddCommGroup E] [Module F E] [Finite E] (V : Global cap)
    (k j : ℕ) (D : ℝ) : Prop where
  pos : 0 ≤ D
  mark : MarkBound E (some k) V j (reserve D j)
  value : ∀ d, j ≤ d → Flat E k V d (reserve D d)

variable {D : ℝ}

lemma input (h : MarkBound E (some k) V j g) (hg : 0 ≤ g) :
    Input E V k j ((1-dyad (j+1))*g) := by
  refine ⟨mul_nonneg (divisor _).le hg,by rwa [reserve_zero],?_⟩
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    rw [reserve_zero]
    intro β G L s w f p hw
    exact (h.bound f p hw).trans ((mean_le fun a => cost_mono V G w
      (subset L s (active a))).trans (Fintype.expect_const _).le)
  | succ d _ ih => exact Flat.lift ih

omit [Finite E] in
lemma run_eq {X Y : Flag E} (e : X.1 = Y.1) (A : Rows E) (r : ℕ) :
    run r A X ↔ run r A Y := by
  induction r generalizing X Y A with
  | zero => rw [run,run,e]
  | succ r ih =>
    rw [run,run,ih (X := cut (A 0) X) (Y := cut (A 0) Y) (congrArg (· ⊓ (A 0).ker) e),e]

lemma mark_mean (hg : Symm G) (H : Input E V k j D) (h : Marked (j+r) G L s m)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i) (hr : r < n) :
    reserve D (j+r) * (∑ i ∈ s, w i) ≤
      𝔼 A : Draw E n, net V G w (keep L s (play r (read A))) (keep L m (run r (read A))) := by
  induction r generalizing L s m n with
  | zero =>
    obtain _|n := n
    · omega
    rw [first_row n (fun A => net V G w (keep L s (play 0 A)) (keep L m (run 0 A)))]
    change _ ≤ 𝔼 a, 𝔼 _ : Draw E n, net V G w (keep L s (active a)) (keep L m (front a))
    simp_rw [Fintype.expect_const,net,Finset.expect_sub_distrib,← Finset.mul_expect]
    have e := mass_mean w L m front (p := 1-dyad j) (fun _ hi => prob_hit (h.dim hi))
    rw [e,le_sub_iff_add_le,← mul_assoc]
    exact H.mark h p hw
  | succ r ih =>
    obtain _|n := n
    · omega
    rw [← Nat.add_assoc] at h ⊢
    refine le_trans (mul_le_mul_of_nonneg_right (ordinary D (j+r)).symm.le
      (Finset.sum_nonneg fun _ _ => hw _))
      (cut_mean hg (links h) p hw (fun A => keep L m (run (r+1) A)) (fun _ => subset _ _ _)
        (fun _ => .inr ⟨H.value _ (by omega),fun _ hi => (kept.mp hi).2.1⟩) ?_)
    intro a
    have e (B : Rows E) :
        keep L m (run (r+1) (prepend a B)) =
        keep (fun i => cut a (L i)) (keep L m (front a)) (run r B) := by
      ext i
      simp only [kept,and_assoc]
      rfl
    simp_rw [e]
    exact ih (h.cut a) (p.front h.flags a (subset _ _ _) (fun _ hi => (kept.mp hi).2))
      (by omega)

lemma above_mean (hg : Symm G) (H : Input E V k j D) (h : Above (j+2+r) G L s m)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i) (hr : r+3 < n) :
    credit V D j (j+2+r+1) * (∑ i ∈ s, w i) ≤
      𝔼 A : Draw E n, net V G w (keep L s (play (r+3) (read A)))
        (keep L m (promote r (read A))) := by
  induction r generalizing L s m n with
  | zero =>
    obtain _|n := n
    · omega
    refine le_trans (mul_le_mul_of_nonneg_right (delayed V D j).symm.le
      (Finset.sum_nonneg fun _ _ => hw _))
      (cut_mean hg h.links p hw (r := 2) (fun A => keep L m (promote 0 A)) (fun _ => subset _ _ _)
        (fun _ => .inl rfl) ?_)
    intro a
    have e (B : Rows E) :
        keep L m (promote 0 (prepend a B)) =
        keep (fun i => cut a (L i)) (keep L m (blank a)) (run 2 B) := by
      ext i
      simp only [kept,and_assoc]
      change _ ∧ (¬hit a (L i).1 ∧ run 2 B (L i)) ↔ _
      by_cases p : hit a (L i).1
      · simp [blank,p]
      · rw [run_eq (X := cut a (L i)) (Y := L i) (inf_eq_left.mpr (miss p))]
        rfl
    simp_rw [e]
    exact mark_mean hg H (h.matching a)
      (p.front h.flags a (subset _ _ _) (fun _ hi => (kept.mp hi).2)) hw (by omega : 2 < n)
  | succ r ih =>
    obtain _|n := n
    · omega
    rw [← Nat.add_assoc (j+2) r 1] at h ⊢
    refine le_trans (mul_le_mul_of_nonneg_right (carry V H.pos j (j+2+r+1) (by omega))
        (Finset.sum_nonneg fun _ _ => hw _))
      (cut_mean hg h.links p hw (r := r+3) (fun A => keep L m (promote (r+1) A))
        (fun _ => subset _ _ _) (fun _ => .inr ⟨H.value _ (by omega),fun _ hi => (kept.mp hi).2.1⟩) ?_)
    intro a
    have e (B : Rows E) :
        keep L m (promote (r+1) (prepend a B)) =
        keep (fun i => cut a (L i)) (keep L m (front a)) (promote r B) := by
      ext i
      simp only [kept,and_assoc]
      rfl
    simp_rw [e]
    exact ih (h.cut a) (p.front h.flags a (subset _ _ _) (fun _ hi => (kept.mp hi).2))
      (by omega)

end Shannon.Layer.Active.Chain
