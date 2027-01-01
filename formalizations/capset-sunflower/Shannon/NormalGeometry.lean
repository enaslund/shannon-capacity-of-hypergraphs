module

public import Shannon.UpperLayers
public import Shannon.Layer
public import Shannon.ProjectiveTower
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# The normal of a projected binary flag

We index the random rows linearly by a space D. Full rank means that
every nonzero combination hits the upper space. The unique nonzero
combination missing the lower space then labels the projected flag.
-/

noncomputable section
namespace Shannon.Layer.Active.Normal
open Tensor Target Flags Projective
open scoped Classical BigOperators

variable {E D β : Type} [AddCommGroup E] [Module F E] [Finite E]
  [AddCommGroup D] [Module F D] [Fintype D] {G : Model β}
  {L : β → Flag E} {s t r : Finset β} {w : β → ℝ} {V : Global cap}
  {X Y Z : Flag E} {d : ℕ} {A : D →ₗ[F] Form E} {p q u : D}

def full (A : D →ₗ[F] Form E) (U : Space E) := ∀ p, p ≠ 0 → hit (A p) U
def flat (A : D →ₗ[F] Form E) (X : Flag E) := ∀ p, ¬hit (A p) X.1 → ¬hit (A p) X.2
def label (A : D →ₗ[F] Form E) (p : D) (X : Flag E) := full A X.2 ∧ ¬hit (A p) X.1

omit [Fintype D] [Finite E] in
lemma cancel {U : Space E} (h : full A U) (he : ∀ x ∈ U, A p x = A q x) : p = q := by
  by_contra ne
  obtain ⟨x, hx, h'⟩ := hit_iff.mp (h (p - q) (sub_ne_zero.mpr ne))
  rw [map_sub, LinearMap.sub_apply, he x hx, sub_self] at h'
  exact zero_ne_one h'

omit [Fintype D] in
lemma unique (h : Dims d X) (hp : p ≠ 0) (hq : q ≠ 0)
    (x : label A p X) (y : label A q X) : p = q := by
  have eq {r : D} (hr : r ≠ 0) (a : label A r X) :
      X.1 = (X.2 ⊓ (A r).ker : Space E) :=
    Submodule.eq_of_le_of_finrank_eq (le_inf h.1 (miss a.2))
      (h.2.1.trans (rank_cut (a.1 r hr) h.2.2).symm)
  apply cancel x.1
  intro v hv
  have e : A p v = 0 ↔ A q v = 0 := by
    have k := SetLike.ext_iff.mp ((eq hp x).symm.trans (eq hq y)) v
    simpa [Submodule.mem_inf, hv] using k
  exact (show ∀ a b : F, (a = 0 ↔ b = 0) → a = b by decide) _ _ e

lemma exists_miss (h : Dims d X) (card : Fintype.card D = 2 ^ (d + 1))
    (A : D →ₗ[F] Form E) : ∃ p ≠ 0, ¬hit (A p) X.1 := by
  let f (p : D) := (A p).comp X.1.subtype
  have low : Fintype.card (Form X.1) < Fintype.card D := by
    rw [card, Module.card_eq_pow_finrank (K := F) (V := Form X.1), Module.finrank_linearMap,
      Module.finrank_self, h.2.1, Nat.mul_one, show Fintype.card F = 2 from ZMod.card 2]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self d)
  have n : ¬Function.Injective f := fun hf => low.not_ge (Fintype.card_le_of_injective f hf)
  unfold Function.Injective at n
  push Not at n
  obtain ⟨p, q, e, hpq⟩ := n
  refine ⟨p - q, sub_ne_zero.mpr hpq, fun a => a fun v hv => ?_⟩
  change A (p - q) v = 0
  rw [map_sub, LinearMap.sub_apply]
  exact sub_eq_zero.mpr (DFunLike.congr_fun e ⟨v, hv⟩)

omit [Fintype D] [Finite E] in
lemma different (h : Edge X Y Z) (x : label A p X) (y : label A q Y)
    (z : label A u Z) (hp : p ≠ 0) (hq : q ≠ 0) : p ≠ q := by
  rintro rfl
  rcases h with ⟨T, a, b, c, e, rfl, rfl, rfl⟩ | ⟨T, a, b, c, rfl, rfl, rfl⟩
  · have k := congrArg (A p) e
    rw [map_add, map_add, map_zero, (hit_adjoin x.2).mp (x.1 p hp),
      (hit_adjoin y.2).mp (y.1 p hp), (hit_adjoin x.2).mp (z.1 p hp)] at k
    exact (by decide : (1 : F) + 1 + 1 ≠ 0) k
  exact x.1 _ hp (adjoin_le (miss x.2) (miss y.2 (here T b)))

omit [Fintype D] in
lemma triangle (h : Edge X Y Z) (dx : Dims d X) (dy : Dims d Y) (dz : Dims d Z)
    (x : label A p X) (y : label A q Y) (z : label A u Z)
    (hp : p ≠ 0) (hq : q ≠ 0) (hu : u ≠ 0) : p + q + u = 0 := by
  have pq := different h x y z hp hq
  have qu := different h.rotate y z x hq hu
  have up := different h.rotate.rotate z x y hu hp
  rcases h with ⟨T, a, b, c, e, rfl, rfl, rfl⟩ | ⟨T, a, b, c, rfl, rfl, rfl⟩
  · exact False.elim (pq (unique dx hp hq x ⟨x.1, y.2⟩))
  have aux {v : D} {a b : E} (h : Dims d (pair T a b)) (r : label A v (pair T a b))
      (hv : v ≠ 0) {w : D} (hw : w ≠ 0) (e : v ≠ w) (m : T ≤ (A w).ker) :
      A w a = 1 := by
    apply ((show ∀ f : F, f = 0 ∨ f = 1 by decide) _).resolve_left
    exact fun he => e (unique h hv hw r ⟨r.1, fun g => g (adjoin_le m he)⟩)
  have tm {v : D} {a b : E} (r : label A v (pair T a b)) :
      T ≤ (A v).ker := (le_adjoin _ _).trans (miss r.2)
  have ax := aux dx x hp hq pq (tm y)
  have az := aux dx x hp hu up.symm (tm z)
  have bx := aux dy y hq hp pq.symm (tm x)
  have bz := aux dy y hq hu qu (tm z)
  apply cancel x.1
  have hm : ¬hit (A (p + q + u)) T := by
    rw [map_add, map_add]
    exact add_miss (add_miss (fun h => h (tm x)) (fun h => h (tm y))) (fun h => h (tm z))
  have ha : A p a = 0 := miss x.2 (here T a)
  have hb : A q b = 0 := miss y.2 (here T b)
  have ra : a ∈ (A (p + q + u)).ker := by simp [ha, ax, az, double]
  have rb : b ∈ (A (p + q + u)).ker := by simp [hb, bx, bz, double]
  intro v hv
  rw [map_zero, LinearMap.zero_apply]
  exact adjoin_le (adjoin_le (miss hm) ra) rb hv

omit [Fintype D] [Finite E] in
lemma blocked {p : D} (hp : p ≠ 0) (hy : ¬hit (A p) Y.1) (e : Edge X Y Z)
    (x : full A X.2) (y : flat A Y) (z : flat A Z) : False := by
  have h := z p (fun g => y p hy (g.mono e.rotate.next))
  have m := miss (show ¬hit (A p) X.1 from fun g => h (g.mono e.rotate.rotate.next))
  rcases e with ⟨T, a, b, c, k, rfl, rfl, rfl⟩ | ⟨T, a, b, c, rfl, rfl, rfl⟩
  · have t := congrArg (A p) k
    have hb : A p b = 0 := miss (y p hy) (here T b)
    have hc : A p c = 0 := miss h (here T c)
    simp only [map_add, hb, hc, add_zero, map_zero] at t
    exact x p hp (adjoin_le m t)
  exact x p hp (adjoin_le m (miss hy (here T b)))

lemma apart (card : Fintype.card D = 2 ^ (d + 1)) (g : Symm G) (h : Attached G L s t)
    (f : System d G L s) (A : D →ₗ[F] Form E) :
    Apart G (keep L s (flat A) ∪ t) (keep L s (flat A) ∪ t)
      (keep L s (fun X => full A X.2)) := by
  intro i j k hi hj hk e
  obtain ⟨sk, pk⟩ := kept.mp hk
  have mix {i j} (hi : i ∈ t) (hj : j ∈ keep L s (flat A) ∪ t) (e : G.H k i j) : False := by
    obtain ⟨sj, eq⟩ := h.pair sk hi (Finset.union_subset_union_left (subset _ _ _) hj) e
    have hj' := (Finset.mem_union.mp hj).resolve_right (Finset.disjoint_left.mp h.dis sj)
    obtain ⟨p, hp, h'⟩ := exists_miss (f.dims sj) card A
    exact (kept.mp hj').2 p h' (eq ▸ pk p hp)
  rcases Finset.mem_union.mp hi with x | x
  swap
  · exact mix x hj (g.rot (g.rot e))
  rcases Finset.mem_union.mp hj with y | y
  swap
  · exact mix y hi (g.swap (g.rot e))
  obtain ⟨si, pi⟩ := kept.mp x
  obtain ⟨sj, pj⟩ := kept.mp y
  obtain ⟨p, hp, hp'⟩ := exists_miss (f.dims si) card A
  obtain ⟨q, hq, hq'⟩ := exists_miss (f.dims sj) card A
  rcases f.edges sk si sj (g.rot (g.rot e)) with ⟨rfl, _⟩ | e | e
  · exact pi p hp' (pk p hp)
  · exact blocked hp hp' e pk pi pj
  exact blocked hq hq' e pk pj pi

end Shannon.Layer.Active.Normal

/-!
## Probability of each normal

Prepending a random row gives full rank if the remaining rows have
full rank on its kernel. For a prescribed normal, the first row must
also vanish on the lower space. A change of coordinates takes this
calculation to any nonzero label.
-/

namespace Shannon.Layer.Active.Normal
open Tensor Target Flags Projective
open scoped Classical BigOperators

variable {E D : Type} [AddCommGroup E] [Module F E] [Finite E] [AddCommGroup D] [Module F D]
  [Fintype D] {X : Flag E} {d : ℕ} {A : D →ₗ[F] Form E}

def prepend (a : Form E) (A : D →ₗ[F] Form E) : F × D →ₗ[F] Form E :=
  (LinearMap.id.smulRight a).coprod A

lemma average (f : (F × D →ₗ[F] Form E) → ℝ) :
    (𝔼 B, f B) = 𝔼 a, 𝔼 A, f (prepend a A) := by
  let e : Form E × (D →ₗ[F] Form E) ≃ (F × D →ₗ[F] Form E) :=
    (Equiv.prodCongr (LinearMap.ringLmapEquivSelf F F (Form E)).symm.toEquiv
      (Equiv.refl _)).trans (LinearMap.coprodEquiv F).toEquiv
  rw [← Fintype.expect_equiv e (fun p => f (prepend p.1 p.2)) _ (fun _ => rfl),
    ← Finset.univ_product_univ, Finset.expect_product]

omit [Fintype D] [Finite E] in
lemma full_prepend {a : Form E} {U : Space E} (ha : hit a U)
    (h : full A (U ⊓ a.ker)) : full (prepend a A) U := by
  rintro ⟨b, p⟩ hp
  by_cases e : p = 0
  · subst p
    have hb : b = 1 := ((show ∀ x : F, x = 0 ∨ x = 1 by decide) _).resolve_left
      (fun he => hp (Prod.ext he rfl))
    simpa [prepend, hb]
  obtain ⟨x, hx, k⟩ := hit_iff.mp (h p e)
  have z : a x = 0 := hx.2
  exact hit_iff.mpr ⟨x, hx.1, by simp [prepend, z, k]⟩

omit [Fintype D] [Finite E] in
lemma flat_front {a : Form E} (ha : front a X) (hX : X.1 ≤ X.2)
    (h : flat A (cut a X)) : flat (prepend a A) X := by
  rintro ⟨b, p⟩ hp
  obtain ⟨x, hx, k⟩ := hit_iff.mp ha
  have c : ¬hit (A p) (cut a X).1 := by
    intro e
    obtain ⟨v, hv, v'⟩ := hit_iff.mp e
    have va : a v = 0 := hv.2
    exact hp (hit_iff.mpr ⟨v, hv.1, by simp [prepend, va, v']⟩)
  intro e
  obtain ⟨v, hv, v'⟩ := hit_iff.mp e
  have w : v + a v • x ∈ (cut a X).2 :=
    ⟨X.2.add_mem hv (X.2.smul_mem _ (hX hx)), by simp [k, double]⟩
  have j : prepend a A (b, p) x = 0 := miss hp hx
  have l : prepend a A (b, p) (v + a v • x) = 1 := by simp [j, v']
  have ra : a (v + a v • x) = 0 := w.2
  exact h p c (hit_iff.mpr ⟨_, w, by simpa [prepend, ra] using l⟩)

omit [Fintype D] [Finite E] in
lemma flat_missed {a : Form E} (ha : missed a X) (hX : X.1 ≤ X.2)
    (h : flat A X) : flat (prepend a A) X := by
  rintro ⟨b, p⟩ hp e
  obtain ⟨v, hv, v'⟩ := hit_iff.mp e
  have va : a v = 0 := miss ha hv
  apply h p _ (hit_iff.mpr ⟨v, hv, by simpa [prepend, va] using v'⟩)
  intro e
  obtain ⟨x, hx, x'⟩ := hit_iff.mp e
  have xa : a x = 0 := miss ha (hX hx)
  exact hp (hit_iff.mpr ⟨x, hx, by simp [prepend, xa, x']⟩)

def volume : ℕ → ℝ
  | 0 => 1
  | n + 1 => den n * volume n

lemma volume_pos (d : ℕ) : 0 < volume d := by
  induction d with
  | zero => exact one_pos
  | succ d ih => exact mul_pos (den_pos _) ih

def Success (E D : Type) [AddCommGroup E] [Module F E] [Finite E]
    [AddCommGroup D] [Module F D] [Fintype D] (d : ℕ) :=
  ∀ U : Space E, Module.finrank F U = d →
    volume d ≤ 𝔼 A : D →ₗ[F] Form E, ind (full A U)

lemma step (h : Success E D d) : Success E (F × D) (d + 1) := by
  intro U hU
  rw [average, volume, den, ← prob_hit hU, Finset.expect_mul]
  apply mean_le
  intro a
  by_cases ha : hit a U
  · rw [show ind (hit a U) = 1 by simp [ind, ha], one_mul]
    refine (h _ (rank_cut ha hU)).trans (mean_le fun A => ?_)
    by_cases e : full A (U ⊓ a.ker)
    · simp [ind, e, full_prepend ha e]
    simp [ind, e]; split <;> norm_num
  rw [show ind (hit a U) = 0 by simp [ind, ha], zero_mul]
  exact mean_nonneg _ fun _ => by unfold ind; split <;> norm_num

omit [Fintype D] in
private lemma swap (p : F × D) (hp : p ≠ 0) :
    ∃ e : (F × D) ≃ₗ[F] (F × D), e p = (1, 0) := by
  obtain ⟨f, hf⟩ : ∃ f : Form (F × D), f p = 1 ∧ f (1, 0) = 1 := by
    rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) p.1 with h | h
    · have he : p.2 ≠ 0 := fun g => hp (Prod.ext h g)
      obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F he
      exact ⟨LinearMap.id.coprod f, by simp [h, hf]⟩
    exact ⟨LinearMap.fst _ _ _, h, rfl⟩
  let k : F × D := p + (1, 0)
  let g : F × D →ₗ[F] F × D := LinearMap.id + f.smulRight k
  have z : f k = 0 := by simp [k, hf, double]
  have i : Function.Involutive g := by
    intro x
    simp [g, z, add_assoc, double]
  exact ⟨⟨g, g, i, i⟩, show g p = _ by simp [g, k, hf, ← add_assoc, double]⟩

lemma chance (h : Success E D d) (hd : Dims d X) {p : F × D} (hp : p ≠ 0) :
    1 / 2 ^ (d + 1) * volume d ≤ 𝔼 B : F × D →ₗ[F] Form E, ind (label B p X) := by
  obtain ⟨e, he⟩ := swap p hp
  let t : (F × D →ₗ[F] Form E) ≃ (F × D →ₗ[F] Form E) :=
    ⟨fun B => B.comp e.toLinearMap, fun B => B.comp e.symm.toLinearMap,
      fun B => LinearMap.ext fun _ => by simp, fun B => LinearMap.ext fun _ => by simp⟩
  have eq (B : F × D →ₗ[F] Form E) : label B (1, 0) X ↔ label (t B) p X := by
    have a : full (t B) X.2 ↔ full B X.2 := by
      refine ⟨fun u r hr => ?_, fun u r hr => u (e r) ((map_ne_zero_iff e e.injective).mpr hr)⟩
      simpa [t] using u (e.symm r) ((map_ne_zero_iff e.symm e.symm.injective).mpr hr)
    rw [label, label, a, show t B p = B (1, 0) by simp [t, he]]
  rw [← Fintype.expect_equiv t (fun B => ind (label B (1, 0) X)) _ (fun B => by rw [eq]),
    average]
  have v : 1 / 2 ^ (d + 1) = 𝔼 a : Form E, ind (¬hit a X.1 ∧ hit a X.2) := by
    have k (a : Form E) : ind (¬hit a X.1 ∧ hit a X.2) = ind (¬hit a X.1) - ind (¬hit a X.2) := by
      by_cases g : hit a X.1
      · simp [ind, g, g.mono hd.1]
      by_cases x : hit a X.2 <;> simp [ind, x, g]
    simp_rw [k, Finset.expect_sub_distrib, prob_miss hd.2.1, prob_miss hd.2.2, pow_succ]
    ring
  rw [v, Finset.expect_mul]
  refine mean_le fun a => ?_
  by_cases k : ¬hit a X.1 ∧ hit a X.2
  · rw [show ind (¬hit a X.1 ∧ hit a X.2) = 1 by simp [ind, k], one_mul]
    refine (h _ (rank_cut k.2 hd.2.2)).trans (mean_le fun A => ?_)
    by_cases j : full A (X.2 ⊓ a.ker)
    · have g : label (prepend a A) (1, 0) X := ⟨full_prepend k.2 j, by simpa [prepend] using k.1⟩
      simp [ind, j, g]
    simp [ind, j]; split <;> norm_num
  rw [show ind (¬hit a X.1 ∧ hit a X.2) = 0 by simp [ind, k], zero_mul]
  exact mean_nonneg _ fun _ => by unfold ind; split <;> norm_num

end Shannon.Layer.Active.Normal
