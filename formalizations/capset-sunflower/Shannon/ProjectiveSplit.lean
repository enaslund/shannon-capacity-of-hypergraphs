module

public import Shannon.ProjectiveFlags

@[expose] public section

/-!
# Projecting binary flags to the signed alphabet

Label the center 0 and the two arms 1 and 2. A weak triple meeting
the center either lies in the center or has its other two labels
equal. Within the center every weak triple is constant.
-/

noncomputable section
namespace Shannon.Layer.Active.Projective
open Tensor Target Flags
open scoped Classical

variable {E : Type} [AddCommGroup E]
  {x y z : Label (Plane E)} {i j : F} {a b c : Fin 3}

private lemma on_ray (h : valid x) (e : x.1.2.2 = 0) : x.1 = ray x.1.1 := by
  have r : x.1.2.1 ≠ 0 := fun t => h.1 (Prod.ext t e)
  exact Prod.ext rfl (Prod.ext (((show ∀ w : F, w = 0 ∨ w = 1 by decide) _).resolve_left r) e)

private lemma different (h : valid x) (e : follows x y.1) : y.1 ≠ x.1 := by
  intro g
  rw [g] at e
  exact e.elim (fun t => h.2.2.2 t.symm) (fun t => h.2.2.1 (by simpa using t.symm))

private lemma next_ray (h : center x) (g : valid y) (e : follows x y.1) :
    y.1 = ray y.1.1 ∧ y.1.1 ≠ x.1.1 := by
  have t : y.1.2.2 = 0 := by
    rcases e with e|e <;> simp [e, h.2.1, h.2.2]
  have r := on_ray g t
  exact ⟨r, fun k => different h.1 e (r.trans ((congrArg ray k).trans (on_ray h.1 h.2.1).symm))⟩

private lemma no_two (h : center x) (g : center y) (v : valid z) (e : cycle x y z) : False := by
  have p := next_ray h g.1 e.1
  have q := next_ray g v e.2.1
  have l : z.1.1 = x.1.1 := (show ∀ i j k : F, i ≠ j → k ≠ i → k = j by decide)
    _ _ _ p.2 q.2
  exact different v e.2.2 ((on_ray h.1 h.2.1).trans ((congrArg ray l).symm.trans q.1.symm))

private lemma normal (h : center x) (e : x.1 = ray i) : down i x.2 = (1, 0) := by
  have t : (x.2.1, x.2.2.1) ≠ ((0 : F), (0 : F)) ∧ (x.2.1, x.2.2.1) ≠ (i, 1) := by
    constructor
    · intro h₀
      have u := Prod.mk.inj h₀
      exact h.1.2.2.1 (Prod.ext u.1 (Prod.ext u.2 h.2.2))
    · intro h₀
      have u := Prod.mk.inj h₀
      apply h.1.2.2.2
      rw [e]
      exact Prod.ext u.1 (Prod.ext u.2 h.2.2)
  exact Prod.ext ((show ∀ i a b : F, (a, b) ≠ (0, 0) ∧ (a, b) ≠ (i, 1) → a + i * b = 1 by decide)
    _ _ _ t) h.2.2

private lemma common (h : center x) (g : valid y) (v : valid z)
    (f : x.1 = y.1) (k : x.1 = z.1) (d : x.2 + y.2 + z.2 = 0 ∨ x.2 + y.2 + z.2 = x.1) :
    low x.1.1 y := by
  have a := on_ray h.1 h.2.1
  have b := f.symm.trans a
  have c := k.symm.trans a
  refine ⟨b, fun e => ?_⟩
  have gy : center y := ⟨g, by rw [← f]; exact h.2.1, e⟩
  have t : z.2.2.2 = 0 := by
    rcases d with d|d <;> have u := congrArg (fun r : Plane E => r.2.2) d <;>
      simpa [h.2.1, h.2.2, e] using u
  have vz : center z := ⟨v, by rw [← k]; exact h.2.1, t⟩
  have u : down x.1.1 (x.2 + y.2 + z.2) = 0 := by
    rcases d with d|d
    · rw [d, map_zero]
    · rw [d, a]
      simp [down, ray, double]
  rw [map_add, map_add, normal h a, normal gy b, normal vz c] at u
  exact (show (1 : F) + 1 + 1 ≠ 0 by decide) (congrArg Prod.fst u)

private lemma alone (h : center x) (g : part b x) : b = 0 := by
  have t (i : F) (f : side i x) : False :=
    f.elim (fun e => e.off h.2.1) (fun e => e.2 h.2.2)
  fin_cases b
  · rfl
  · exact (t 0 g).elim
  · exact (t 1 g).elim

private def color (i : F) : Fin 3 := if i = 0 then 1 else 2

private lemma lowest (h : low i x) (g : part b x) : b = color i := by
  have t (j : F) (f : side j x) : j = i := by
    rcases f with f|f
    · exact (f.off (congrArg (fun r : Plane E => r.2.2) h.1)).elim
    exact congrArg Prod.fst (f.1.symm.trans h.1)
  fin_cases b
  · exact (h.2 (show center x from g).2.2).elim
  · rw [← t 0 g]; rfl
  · rw [← t 1 g]; rfl

variable [Module F E]

private lemma around (h : center x) (g : part b y) (v : part c z) (e : cycle x y z) :
    b = c := by
  have d := next_ray h g.valid e.1
  have l : low y.1.1 y :=
    ⟨d.1, fun r => no_two h ⟨g.valid, congrArg (fun r : Plane E => r.2.2) d.1, r⟩ v.valid e⟩
  have off := l.next e.2.1
  have t (j : F) (f : side j z) : j = y.1.1 := by
    rcases f with f|f
    · refine (show ∀ i j k : F, i ≠ k → j ≠ k → j = i by decide) _ _ _ d.2 ?_
      intro p
      subst j
      exact f.avoid ((on_ray h.1 h.2.1) ▸ e.2.2)
    exact (off (congrArg (fun r : Plane E => r.2.2) f.1)).elim
  rw [lowest l g]
  fin_cases c
  · exact (off (show center z from v).2.1).elim
  · rw [← t 0 v]; rfl
  · rw [← t 1 v]; rfl

private lemma through (h : center x) (g : part b y) (v : part c z)
    (e : (flags _).H x y z) : b = c := by
  rcases e with ⟨rfl, rfl⟩|⟨p, q, d⟩|e|e
  · rw [alone h g, alone h v]
  · have u : x.2 + z.2 + y.2 = 0 ∨ x.2 + z.2 + y.2 = x.1 := by rwa [add_right_comm]
    rw [lowest (common h g.valid v.valid p q d) g, lowest (common h v.valid g.valid q p u) v]
  · exact around h g v e
  · exact (around h v g e).symm

lemma project (h : part a x) (g : part b y) (v : part c z) (e : (flags _).H x y z) :
    Ak 2 a b c := by
  by_cases ha : a = 0
  · subst a; exact .inr (.inr (.inl ⟨rfl, through h g v e⟩))
  by_cases hb : b = 0
  · subst b; exact .inr (.inr (.inr (.inl ⟨rfl, (through g v h (flags_rotate e)).symm⟩)))
  by_cases hc : c = 0
  · subst c; exact .inr (.inr (.inr (.inr ⟨rfl, through v h g (flags_rotate (flags_rotate e))⟩)))
  exact .inr (.inl ⟨ha, hb, hc⟩)

omit [Module F E] in
lemma isolated (h : center x) (g : center y) (v : center z) (e : (flags _).H x y z) :
    x = y ∧ y = z := by
  rcases e with t|⟨p, q, d⟩|e|e
  · exact t
  · exact ((common h g.1 v.1 p q d).2 g.2.2).elim
  · exact (no_two h g v.1 e).elim
  · exact (no_two h v g.1 e).elim

end Shannon.Layer.Active.Projective

/-!
## Prices of a projected arm

A weak triple within an arm cannot mix its high and low parts.
We can therefore add the two contributions. The high part gives
four copies of the ray estimate and the low part four copies of
the point estimate.
-/

namespace Shannon.Layer.Active.Projective
open Tensor Target Flags
open scoped Classical

variable {T : Graph} (V : Global T) {E : Type} [AddCommGroup E]
  {x y z : Label (Plane E)} {i : F}

private lemma ll (a : low i x) (b : low i y) (c : low i z) (e : link x y z) :
    x.2.2.2 + y.2.2.2 + z.2.2.2 = 0 := by
  rcases e with ⟨_, _, d⟩|t|t
  · rcases d with d|d
    · exact congrArg (fun u : Plane E => u.2.2) d
    exact congrArg (fun u : Plane E => u.2.2) (d.trans a.1)
  · exact (a.next t.1 (congrArg (fun u : Plane E => u.2.2) b.1)).elim
  · exact (a.next t.1 (congrArg (fun u : Plane E => u.2.2) c.1)).elim

variable [Module F E]

private lemma apart (a : high i x) (b : low i y) (c : side i z) (e : (flags _).H x y z) :
    False := by
  have ne : x.1 ≠ y.1 := fun t => a.off (congrArg (fun u : Plane E => u.2.2) (t.trans b.1))
  rcases e with ⟨rfl, rfl⟩|⟨t, _⟩|t|t
  · exact ne rfl
  · exact ne t
  · exact a.no_low b t.1
  · exact c.elim (fun h => h.no_low b t.2.1) (fun h => a.no_low h t.1)

omit [Module F E] in
private lemma rev (e : (flags _).H x y z) : (flags _).H x z y := by
  rcases e with ⟨rfl, rfl⟩|⟨a, b, u⟩|t|t
  · exact (flags _).diag _
  · exact .inr (.inl ⟨b, a, by rwa [add_right_comm]⟩)
  · exact .inr (.inr (.inr t))
  · exact .inr (.inr (.inl t))

variable (E) [Fintype E]

def domain := Finset.univ.filter (valid (E := E))
def rays := value V (flags _) (domain E)

private def rise (i : F) (u : F × E) (j : F) : Plane E := (u.1 + i * j, j, u.2)

private lemma high_value (i : F) : 4 * rays V E ≤
    value V (flags _) (Finset.univ.filter (high (E := E) i)) := by
  let f := Prod.map (down (E := E) i) (down (E := E) i)
  let e (u : Label (F × E)) (k : F × F) := (rise E i u.1 k.1, rise E i u.2 k.2)
  have l (u : Label (F × E)) (k : F × F) : f (e u k) = u := by
    simp [e, rise, f, down, add_assoc, double]
  have h := lift V (flags _) (flags _) (Finset.univ.filter (high (E := E) i)) (domain E) f e
    (fun _ _ _ _ d => congrArg (fun x : Label (Plane E) => (x.1.2.1, x.2.2.1)) d)
    (by
      intro u hu k
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, l u k⟩
      change valid (f (e u k))
      rw [l]
      exact (Finset.mem_filter.mp hu).2)
    (by
      rintro a b c _ _ _ (⟨rfl, rfl⟩|t)
      · exact (flags _).diag _
      · exact .inr (t.map (down i)))
    (by
      rintro a b c ha _ _ (d|t) p q
      · exact d
      have g : distinct (f a) := (show high i a from (Finset.mem_filter.mp ha).2).2
      have u : link (f a) (f b) (f c) := t.map (down i)
      rw [← q, ← p] at u
      exact (g.irrefl u).elim)
  simpa [rays, Fintype.card_prod, show Fintype.card F = 2 from ZMod.card 2] using h

private lemma low_value (i : F) : 4 * points V E ≤
    value V (flags _) (Finset.univ.filter (low (E := E) i)) := by
  let f (x : Label (Plane E)) := x.2.2.2
  let e (u : E) (k : F × F) : Label (Plane E) := (ray i, k.1, k.2, u)
  have h := lift V (flags _) (point E) (Finset.univ.filter (low (E := E) i)) (nz E) f e
    (fun _ _ _ _ d => congrArg (fun x : Label (Plane E) => (x.2.1, x.2.2.1)) d)
    (by intro u hu k; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (in_nz E).mp hu⟩, rfl⟩)
    (by
      rintro a b c ha hb hc (⟨rfl, rfl⟩|t)
      · exact (point _).diag _
      exact .inr (ll (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        (Finset.mem_filter.mp hc).2 t))
    (by
      rintro a b c ha hb hc (d|t) p q
      · exact d
      have A := (Finset.mem_filter.mp ha).2
      have u : f a + f b + f c = 0 :=
        ll A (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2 t
      rw [←q, ←p, double, zero_add] at u
      exact (A.2 u).elim)
  simpa [points, Fintype.card_prod, show Fintype.card F = 2 from ZMod.card 2] using h

private lemma arm_value (i : F) : 4 * rays V E + 4 * points V E ≤
    value V (flags _) (Finset.univ.filter (side (E := E) i)) := by
  let t (j : Fin 2) := Finset.univ.filter (![high i, low i] j : Label (Plane E) → Prop)
  let p := ![4 * rays V E, 4 * points V E]
  have nn (a : Fin 2) : 0 ≤ p a := by
    fin_cases a <;> simp only [p,
      points, rays, value] <;> exact mul_nonneg (by norm_num) (cost_nonneg _ _ _ _)
  have id : (independent _).price V p = 4 * rays V E + 4 * points V E := by
    rw [independent_price V p nn, Fin.sum_univ_two]
    rfl
  rw [← id]
  apply quotient V _ (fun _ => 1) _ _ t _ (fun _ => zero_le_one)
  · intro j x hx
    apply Finset.mem_filter.mpr
    have q := (Finset.mem_filter.mp hx).2
    refine ⟨Finset.mem_univ _, ?_⟩
    fin_cases j
    · exact .inl q
    · exact .inr q
  · intro a b c x y z hx hy hz e
    have a' := (Finset.mem_filter.mp hx).2
    have b' := (Finset.mem_filter.mp hy).2
    have c' := (Finset.mem_filter.mp hz).2
    have eq {a b : Fin 2} {x y z : Label (Plane E)} (h : x ∈ t a) (g : y ∈ t b)
        (u : side i z) (r : (flags _).H x y z) : a = b := by
      have v := (Finset.mem_filter.mp h).2
      have w := (Finset.mem_filter.mp g).2
      fin_cases a <;> fin_cases b
      · rfl
      · exact (apart v w u r).elim
      · exact (apart w v u (rev (flags_rotate r))).elim
      · rfl
    exact ⟨eq hx hy (by fin_cases c; exact .inl c'; exact .inr c') e,
      eq hy hz (by fin_cases a; exact .inl a'; exact .inr a') (flags_rotate e)⟩
  · intro j
    fin_cases j
    · exact high_value V E i
    · exact low_value V E i

omit [Module F E] in
private lemma center_value : 4 ≤
    value V (flags _) (Finset.univ.filter (center (E := E))) := by
  let e (k : F × F) : Label (Plane E) := (ray k.1, 1 + k.1 * k.2, k.2, 0)
  have h : ∀ k, center (e k) := by
    rintro ⟨a, b⟩
    simp [e, center, valid, distinct, ray]
    revert a b
    decide
  have b := count V (flags _) (Finset.univ.filter (center (E := E))) e
    (fun _ _ u => congrArg (fun x : Label (Plane E) => (x.1.1, x.2.2.1)) u)
    (fun k => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h k⟩) (fun _ _ _ x y z =>
      isolated (Finset.mem_filter.mp x).2 (Finset.mem_filter.mp y).2 (Finset.mem_filter.mp z).2)
  simpa [Fintype.card_prod, show Fintype.card F = 2 from ZMod.card 2] using b

lemma ray_step : let u := 4 * rays V E + 4 * points V E
    A V 4 u u ≤ rays V (F × E) := by
  intro u
  apply quotient V _ (fun _ => 1) signed _ (fun i => Finset.univ.filter (part (E := E) i))
    _ (fun _ => zero_le_one)
  · exact fun _ _ h => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, part.valid (Finset.mem_filter.mp h).2⟩
  · exact fun _ _ _ _ _ _ x y z => project (Finset.mem_filter.mp x).2
      (Finset.mem_filter.mp y).2 (Finset.mem_filter.mp z).2
  · intro j
    fin_cases j
    · exact center_value V E
    · exact arm_value V E 0
    · exact arm_value V E 1

end Shannon.Layer.Active.Projective
