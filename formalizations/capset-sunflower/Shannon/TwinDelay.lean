module

public import Shannon.TwinCut

@[expose] public section

/-!
# Pricing two uses of the same row

Both tests use the same two forms. We first compare the flags that
survive each insertion. On their overlap the cuts agree, so a second
insertion does not force a second discount. We can then average over
one fresh row.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Twin
open Tensor Target Flags Axial
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {β : Type} {G : Model β}
  {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ} {d : ℕ}

def survivors (L : β → Flag E) (s : Finset β) (a b : Form E) :=
  keep (fun i => cut a (L i)) (keep L s (front a)) (front b)

lemma after_one (h : Above d G L s m) (a : Form E) :
    Linked d G (fun i => cut a (L i)) (keep L s (front a)) m := by
  have ds {i} (hi : i ∈ keep L s (front a)) := h.dis (kept.mp hi).1
  refine ⟨h.flags.after_cut a (subset _ _ _) (fun _ hi => (kept.mp hi).2), fun _ => ds, ?_⟩
  have sub : keep L s (front a) ∪ m ⊆ s ∪ m := Finset.union_subset_union_left (subset _ _ _)
  have mem {i} (hi : i ∈ keep L s (front a) ∪ m) (si : i ∈ s) : i ∈ keep L s (front a) :=
    (Finset.mem_union.mp hi).resolve_right (h.dis si)
  intro i j k hi hj hk e
  exact (h.pair hi (sub hj) (sub hk) e).imp_right fun ⟨sj, sk, r, _, eq⟩ =>
    ⟨mem hj sj, mem hk sk, inf_le_inf_right _ r, congrArg (· ⊓ a.ker) eq⟩

lemma after_two (h : Above (d + 1) G L s m) (a b : Form E) :
    Marked d G (fun i => cut b (cut a (L i))) (survivors L s a b) (keep L m (one a b)) := by
  have f := (after_one h a).flags.after_cut b
    (subset (fun i => cut a (L i)) (keep L s (front a)) (front b)) (fun _ hi => (kept.mp hi).2)
  have fs : survivors L s a b ⊆ s := (subset _ _ _).trans (subset _ _ _)
  have dim {i} (hi : i ∈ keep L m (one a b)) :=
    one.dim (kept.mp hi).2 (h.dim (kept.mp hi).1)
  refine ⟨f, fun _ hi hj => h.dis (fs hi) (kept.mp hj).1, fun _ => dim, ?_⟩
  have sub : survivors L s a b ∪ keep L m (one a b) ⊆ s ∪ m :=
    Finset.union_subset_union fs (subset _ _ _)
  have mem {i} (hi : i ∈ survivors L s a b ∪ keep L m (one a b)) (si : i ∈ s) :
      i ∈ survivors L s a b :=
    (Finset.mem_union.mp hi).resolve_right fun hm => h.dis si (kept.mp hm).1
  intro i j k hi hj hk e
  have same {z} (hz : z ∈ survivors L s a b) (p : (L i).1 ≤ (L z).1) :
      (cut b (cut a (L i))).1 = (cut b (cut a (L z))).1 :=
    Submodule.eq_of_le_of_finrank_eq (inf_le_inf_right _ (inf_le_inf_right _ p))
      ((dim hi).trans (f.dims hz).2.1.symm)
  rcases h.pair (kept.mp hi).1 (sub hj) (sub hk) e with y | ⟨sj, sk, p, q, g⟩
  · exact .inl y
  have ep := same (mem hj sj) p
  exact .inr ⟨mem hj sj, mem hk sk, ep, Prod.ext (ep.symm.trans (same (mem hk sk) q))
    (congrArg (fun x => (x ⊓ a.ker) ⊓ b.ker) g)⟩

/-! ## A repeated insertion row costs no discount -/

variable {V : Global cap} {j n k : ℕ} {g : ℝ}

omit [Finite E] in
lemma eq_on {a b : Form E} {U T : Space E} (q : ¬ hit (a + b) U) (e : T ≤ U) :
    hit a T ↔ hit b T := by
  have m (x) (hx : x ∈ T) : a x = b x :=
    add_right_cancel ((show a x + b x = 0 from miss q (e hx)).trans (double _).symm)
  rw [hit_iff, hit_iff]
  exact ⟨fun ⟨x, hx, t⟩ => ⟨x, hx, (m x hx).symm.trans t⟩, fun ⟨x, hx, t⟩ => ⟨x, hx,
    (m x hx).trans t⟩⟩

def hold (L : β → Flag E) (s : Finset β) (a b : Form E) :=
  keep L (keep L s (front a)) (missed b)

omit [Finite E] in
lemma hold_left (L : β → Flag E) (s : Finset β) (a b : Form E) :
    hold L s a b ⊆ keep (fun i => cut a (L i)) (keep L s (front a)) (missed b) := by
  intro i hi
  exact kept.mpr ⟨(kept.mp hi).1, fun e => (kept.mp hi).2 ((show hit b _ from e).mono inf_le_left)⟩

omit [Finite E] in
lemma hold_right (L : β → Flag E) (s : Finset β) (a b : Form E) :
    hold L s a (a + b) ⊆ keep (fun i => cut a (L i)) (keep L s (front a)) (missed b) := by
  intro i hi
  refine kept.mpr ⟨(kept.mp hi).1, ?_⟩
  rw [missed, ← eq_on (a := a) (b := b) (U := (L i).2) (kept.mp hi).2 (T :=
    (cut a (L i)).2) inf_le_left]
  exact fun e => e inf_le_right

variable {a b : Form E}

lemma apart (h : Above (d + 1) G L s m) (g : Symm G)
    (ht : t ⊆ survivors L s a b) (hu : u ⊆ keep L m (one a b)) :
    let X := hold L s a (a + b)
    let Y := hold L s a b
    let Z := t ∪ u
    Apart G X (X ∪ (Y ∪ Z)) (Y ∪ Z) := by
  intro X Y Z
  let f := after_one h a
  let R := keep (fun i => cut a (L i)) (keep L s (front a)) (missed b)
  have py : Y ⊆ R := hold_left _ _ _ _
  have px : X ⊆ R := hold_right _ _ _ _
  have um : u ⊆ m := hu.trans (subset _ _ _)
  have nz : Apart G X Z (R ∪ Z) := by
    intro i j k hi hj hk e
    obtain ⟨rk, _⟩ := (f.attach g ht um).pair (px hi) hj hk e
    rcases Finset.mem_union.mp hj with tj | uj
    · have sep := f.flags.separate e (.inr (px hi)) (.inl (ht tj)) (.inr rk)
      have bad {i} (x : i ∈ survivors L s a b) (y : i ∈ R) :=
        (kept.mp y).2 ((show hit b (cut a (L i)).1 from (kept.mp x).2).mono
          (f.flags.dims (kept.mp x).1).1)
      exact sep.elim (fun z => bad z.1 (px hi)) (fun z => bad (ht tj) z.2.1)
    have si := (kept.mp (kept.mp hi).1).1
    have sk := (kept.mp (kept.mp rk).1).1
    rcases h.pair (um uj) (Finset.mem_union_left _ si) (Finset.mem_union_left _ sk)
      (.inl (g.swap e)) with ⟨rfl, rfl⟩ | ⟨_, _, q, _⟩
    · exact h.dis si (um uj)
    have eq := eq_on (a := a) (b := b) (kept.mp hi).2 (q.trans (h.flags.dims si).1)
    exact (kept.mp (hu uj)).2.elim (fun y => y.1 (eq.mpr y.2)) (fun y => y.2 (eq.mp y.1))
  have xm : X ⊆ keep L s (front b) := by
    intro i hi
    have si := (kept.mp (kept.mp hi).1).1
    exact kept.mpr ⟨si, (eq_on (a := a) (b := b) (kept.mp hi).2 (h.flags.dims si).1).mp
      (kept.mp (kept.mp hi).1).2⟩
  have ym : Y ⊆ keep L s (missed b) := fun _ hi =>
    kept.mpr ⟨(kept.mp (kept.mp hi).1).1, (kept.mp hi).2⟩
  have sub : X ∪ (Y ∪ Z) ⊆ R ∪ Z :=
    Finset.union_subset (px.trans Finset.subset_union_left) (Finset.union_subset_union_left py)
  intro i j k hi hj hk e
  rcases Finset.mem_union.mp hk with ky | kz
  swap
  · exact nz hi kz (sub hj) (g.swap (g.rot (g.rot e)))
  have p : j ∈ keep L s (front b) ∨ j ∈ keep L s (missed b) := by
    rcases Finset.mem_union.mp hj with jx | jyz
    · exact .inl (xm jx)
    rcases Finset.mem_union.mp jyz with jy | jz
    · exact .inr (ym jy)
    exact (nz hi jz (Finset.mem_union_left _ (py ky)) e).elim
  have sep := h.flags.separate e (.inl (xm hi)) p (.inr (ym ky))
  have bad {i} (x : i ∈ keep L s (front b)) (y : i ∈ keep L s (missed b)) :=
    (kept.mp y).2 ((show hit b (L i).1 from (kept.mp x).2).mono (h.flags.dims (kept.mp x).1).1)
  exact sep.elim (fun z => bad z.2.2 (ym ky)) (fun z => bad (xm hi) z.1)

lemma refund (V : Global cap) (hd : 6 ≤ d + 1) (h : Above (d + 1) G L s m) (hg : Symm G)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i)
    (ht : t ⊆ survivors L s a b) (hu : u ⊆ keep L m (one a b)) (val : Flat E k V (d + 1) g) :
    cost V G w (t ∪ u) + ((normalRate V) / den (d + 1) * (∑ i ∈ hold L s a b, w i) +
      g * ∑ i ∈ hold L s a (a + b), w i) ≤
      cost V G w (keep (fun i => cut a (L i)) (keep L s (front a)) (missed b) ∪ (t ∪ u)) := by
  let f := after_one h a
  have q := p.front h.flags a (subset L s (front a)) (fun _ hi => (kept.mp hi).2)
  have hy := hold_left L s a b
  have hx := hold_right L s a b
  have sub := hx.trans (subset _ _ _)
  have e := ((f.attach hg ht (hu.trans (subset _ _ _))).sub hy).normal_charge V hg hw hd
    (f.flags.sub (hy.trans (subset _ _ _)))
  have sep := apart h hg ht hu
  rw [← add_assoc, add_comm]
  exact (add_le_add (val (f.flags.sub sub) (q.sub sub) hw) e).trans
    (sum_cost V hw (hx.trans Finset.subset_union_left) (Finset.union_subset_union_left hy) hg
      (fun _ _ _ x y z => sep x (Finset.mem_union_left _ y) z)
      (fun _ _ _ x y z t => sep z (Finset.mem_union_right _ x) y (hg.rot (hg.rot t))))

/-! ## Expected cost of the second row -/

variable {D z : ℝ} {P Q : Test E}

def second (V : Global cap) (D : ℝ) (j : ℕ) :=
  (1 - dyad (j + 2)) * reserve D (j + 1) + dyad (j + 4) *
    (reserve (normalRate V) (j + 2) + reserve D (j + 2))

lemma second_mean {δ : ℝ} (hδ : 0 ≤ δ) (hj : 4 ≤ j) (H : Plan k j V P Q D z)
    (h : Above (j + 2) G L s m)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i) (a : Form E) (hn : 2 < n) :
    (second V D j + (1 - dyad (j + 2)) * reserve D (j + 1) * δ) * (∑ i ∈ keep L s (front a), w i) ≤
      𝔼 B : Draw E (n + 1), (cost V G (bid (fun i => cut a (L i))
        (keep L s (front a)) 1 (read B) w δ) (test (late P) L s a 1 (read B) ∪
        keep L m (insert Q (prepend a (read B)))) - z *
          (∑ i ∈ keep L m (one a (read B 0)), w i)) := by
  let Z := keep L s (front a)
  let Y (b : Form E) := ∑ i ∈ hold L s a b, w i
  let R (b : Form E) := ∑ i ∈ survivors L s a b, w i
  let t := reserve (normalRate V) (j + 2)
  let u := reserve D (j + 2)
  let La (i : β) := cut a (L i)
  let pay (B : Rows E) := cost V G (bid La Z 1 B w δ)
    (test (late P) L s a 1 B ∪ keep L m (insert Q (prepend a B))) -
    z * (∑ i ∈ keep L m (one a (B 0)), w i)
  have f := after_one h a
  have hp := p.front h.flags a (subset L s (front a)) (fun _ hi => (kept.mp hi).2)
  have m₁ : (𝔼 b, R b) = (1 - dyad (j + 2)) * ∑ i ∈ Z, w i :=
    mass_mean w La Z front (fun _ hi => prob_hit (f.flags.dims hi).2.1)
  have m₂ : (𝔼 b, Y b) = dyad (j + 4) * ∑ i ∈ Z, w i :=
    mass_mean w L Z missed (fun _ hi => prob_miss (h.flags.dims (kept.mp hi).1).2.2)
  have m₃ : (𝔼 b, Y (a + b)) = 𝔼 b, Y b :=
    Fintype.expect_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
  rw [first_row n pay]
  refine le_trans (b := reserve D (j + 1) * ((1 + δ) * (𝔼 b, R b)) +
    (t * (𝔼 b, Y b) + u * (𝔼 b, Y (a + b)))) ?_ ?_
  · rw [m₃, m₂, m₁]
    unfold second t u Z; exact le_of_eq (by ring)
  simp_rw [Finset.mul_expect, ← Finset.expect_add_distrib]
  apply mean_le
  intro b
  rw [← Fintype.expect_const (ι := Draw E n) (t * Y b + u * Y (a + b))]
  let v := bid La Z 1 (prepend b 0) w δ
  have hv : ∀ i, 0 ≤ v i := bid_pos hw hδ
  have plus : (1 + δ) * R b = ∑ i ∈ survivors L s a b, v i := by
    rw [show R b = ∑ i ∈ survivors L s a b, w i by rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (ite_eq_left (And.intro (kept.mp hi).1 (And.intro (kept.mp hi).2 trivial))).symm
  have same : ∑ i ∈ keep L m (one a b), v i = ∑ i ∈ keep L m (one a b), w i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact ite_eq_right fun p => h.dis (kept.mp p.1).1 (kept.mp hi).1
  have last := H.last (after_two h a b)
    (hp.front f.flags b (subset _ _ _) (fun _ hi => (kept.mp hi).2)) hv hn
  rw [same] at last
  rw [plus]
  refine (add_le_add last le_rfl).trans ?_
  rw [← Finset.expect_add_distrib]
  apply mean_le
  intro A
  let T := test (late P) La Z b 0 (read A)
  let U := keep (fun i => cut b (La i)) (keep L m (one a b)) (late Q (read A))
  have eq : keep L m (insert Q (prepend a (prepend b (read A)))) = U := by
    ext i
    simp only [U, kept, and_assoc]
    rfl
  have sp := refund V (by omega) h (p k rfl).1 p hv (t := T) (u := U) (a := a) (b := b)
    (test_front _ _ _ _ _ _) (subset _ _ _) (H.value _ (by omega))
  have incl : keep La Z (missed b) ∪ (T ∪ U) ⊆ test (late P) L s a 1 (prepend b (read A)) ∪ U := by
    intro i hi
    rcases Finset.mem_union.mp hi with mi | hi
    · exact Finset.mem_union_left _ (kept.mpr ⟨(kept.mp mi).1, .inl (kept.mp mi).2⟩)
    · exact (Finset.union_subset_union (fun _ => advance) (Finset.Subset.refl _)) hi
  have fixed {d} (p : hold L s a d ⊆ keep La Z (missed b)) :
      ∑ i ∈ hold L s a d, v i = Y d := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact ite_eq_right fun z => (kept.mp (p hi)).2 ((show hit b (La i).1 from z.2.1).mono
      (f.flags.dims z.1).1)
  rw [fixed (hold_left _ _ _ _), fixed (hold_right _ _ _ _)] at sp
  have coincide : bid La Z 1 (prepend b (read A)) w δ = v := by
    funext i
    simp [bid, v, steps, prepend]
  unfold pay
  rw [eq, coincide, sub_add_eq_add_sub]
  exact sub_le_sub (sp.trans (cost_mono V G v incl)) le_rfl

end Shannon.Layer.Active.Chain.Twin

/-!
## The expected contribution of one rank

At dimension seven, the two insertion rows leave a fraction 511/65536
of the normalized price to the projection estimate. Flags reaching
the terminal test earn an additional δ times their original weight.

At each preceding cut the coefficient of the projection estimate
is multiplied by 1 − 2⁻⁽ᵈ⁺¹⁾. The product from dimension eight
through d lies between 255/256 + x and (1 + x)/(1 + 1/256), where
x = 2⁻⁽ᵈ⁺¹⁾. The proof of `carry` propagates these two affine bounds
together. Setting x = 0 gives the uniform lower bound `gain`.
-/

namespace Shannon.Layer.Active.Chain.Twin
open Tensor Target Flags Axial
open scoped Classical BigOperators

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E] {β : Type} {G : Model β}
  {L : β → Flag E} {s m : Finset β} {w : β → ℝ} {V : Global cap} {n r k : ℕ}

variable {D z : ℝ} {P Q : Test E}

variable {δ : ℝ}

def rewardPart (V : Global cap) (D δ : ℝ) :=
  511 / 65536 * normalRate V + 32385 / 32768 * δ * D

def gain (V : Global cap) (D δ : ℝ) :=
  65281 / 65792 * D + 255 / 256 * rewardPart V D δ

def credit (V : Global cap) (D δ : ℝ) (d : ℕ) :=
  let x := dyad (d + 1)
  reserve ((1 - 511 / 65792 * (1 + x)) * D + (255 / 256 + x) * rewardPart V D δ) d

lemma gain_pos (V : Global cap) (hD : 0 ≤ D) (hδ : 0 ≤ δ) : 0 ≤ gain V D δ := by
  have := normalRate_nonneg V
  unfold gain rewardPart
  positivity

lemma credit_le (V : Global cap) (hD : 0 ≤ D) (hδ : 0 ≤ δ) (d : ℕ) :
    gain V D δ ≤ credit V D δ d := by
  apply (le_div_iff₀ (divisor d)).mpr
  have h : 0 ≤ rewardPart V D δ := by
    have := normalRate_nonneg V
    unfold rewardPart
    positivity
  unfold gain
  linarith only [mul_nonneg (dyad_pos (d + 1)).le hD, mul_nonneg (dyad_pos (d + 1)).le h]

private lemma carry (V : Global cap) (hD : 0 ≤ D) (hδ : 0 ≤ δ) (d : ℕ) (hd : 7 ≤ d) :
    credit V D δ (d + 1) ≤ evolve (d + 1) (credit V D δ d) (reserve D (d + 1)) := by
  have h : 0 ≤ rewardPart V D δ := by
    have := normalRate_nonneg V
    unfold rewardPart
    positivity
  have e : dyad (d + 1) ≤ 1 / 256 := by
    unfold dyad
    exact one_div_le_one_div_of_le (by positivity)
      ((by norm_num : (256 : ℝ) ≤ 2 ^ 8).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  simp only [credit, evolve, reserve, mul_div_cancel₀ _ (divisor d).ne']
  apply (div_le_iff₀ (divisor (d + 1))).mpr
  rw [add_mul _ _ (1 - dyad (d + 1 + 1)), mul_assoc (dyad (d + 1 + 1)),
    div_mul_cancel₀ _ (divisor _).ne', dyad_succ (d + 1)]
  linarith only [mul_nonneg (sq_nonneg (dyad (d + 1))) hD,
    mul_nonneg (mul_nonneg (dyad_pos (d + 1)).le (sub_nonneg.mpr e)) h]

theorem mean (hδ : 0 ≤ δ) (H : Plan k 4 V P Q D z) (h : Above (6 + r) G L s m)
    (p : Scope (some k) G L s) (hw : ∀ i, 0 ≤ w i) (hr : r + 4 < n) :
    credit V D δ (6 + r + 1) * (∑ i ∈ s, w i) ≤
      𝔼 A : Draw E n, (cost V G (bid L s (r + 2) (read A) w δ)
        (keep L s (route (late P) (r + 2) (read A)) ∪
        keep L m (pick Q r (read A))) - z * (∑ i ∈ keep L m (eligible r (read A)), w i)) := by
  induction r generalizing L s m n with
  | zero =>
    obtain _|_|n := n
    · omega
    · omega
    have start : credit V D δ 7 = evolve 7
        (second V D 4 + (1 - dyad 6) * reserve D 5 * δ) (normalRate V / den 7) := by
      norm_num [credit, evolve, second, rewardPart, reserve, dyad, den]
      ring
    refine le_trans (mul_le_mul_of_nonneg_right start.le
      (Finset.sum_nonneg fun _ _ => hw _))
      (cut_mean hδ (by omega) (p k rfl).1 h.links p hw (r := 1) (fun A => keep L m (pick Q 0 A))
        (fun A => z * (∑ i ∈ keep L m (eligible 0 A), w i)) (fun _ => subset _ _ _)
        (fun _ => .inl rfl) (fun a => second_mean hδ le_rfl H h p hw a (by omega : 2 < n)))
  | succ r ih =>
    obtain _|n := n
    · omega
    refine le_trans (mul_le_mul_of_nonneg_right (carry V H.pos hδ (6 + r + 1) (by omega))
        (Finset.sum_nonneg fun _ _ => hw _))
      (cut_mean hδ (by omega) (p k rfl).1 h.links p hw (r := r + 2)
        (fun A => keep L m (pick Q (r + 1) A))
        (fun A => z * (∑ i ∈ keep L m (eligible (r + 1) A), w i))
        (fun _ => subset _ _ _) (fun _ => .inr ⟨H.value _ (by omega),
          fun _ hi => (kept.mp hi).2.1⟩) ?_)
    intro a
    have e (B : Rows E) :
        keep L m (pick Q (r + 1) (prepend a B)) =
        keep (fun i => cut a (L i)) (keep L m (front a)) (pick Q r B) := by
      ext i
      simp only [kept, and_assoc]
      rfl
    have f (B : Rows E) :
        keep L m (eligible (r + 1) (prepend a B)) =
        keep (fun i => cut a (L i)) (keep L m (front a)) (eligible r B) := by
      ext i
      simp only [kept, and_assoc]
      rfl
    simp_rw [e, f]
    exact ih (h.cut a) (p.front h.flags a (subset _ _ _) (fun _ hi => (kept.mp hi).2))
      (by omega)

end Shannon.Layer.Active.Chain.Twin
