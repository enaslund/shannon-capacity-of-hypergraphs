module

public import Shannon.OrbitTable
public import Shannon.Layer

@[expose] public section

/-!
# Pricing flags with two outside axes

The isolated types pay in full. The four disjoint triples together
pay at least `Θ(C₃)/3` of their total weight. Combine the two amounts
before applying the ordered gate and averaging over the 168 bases.
-/

noncomputable section
namespace Shannon.Layer.Active.Orbit
open Tensor Target Shade
open scoped Classical BigOperators

variable {β : Type} {G : Model β} {s : Finset β} {w : β → ℝ} (V : Global cap)

def Split (G : Model β) (s : Finset β) (f : β → Shade) :=
  ∀ ⦃i j k⦄, i ∈ s → j ∈ s → k ∈ s → G.H i j k →
    (i = j ∧ j = k) ∨ allowed (f i) (f j) (f k)

def cell (s : Finset β) (f : β → Shade) (p : Shade → Prop) [DecidablePred p] :=
  s.filter fun i => p (f i)

variable {f : β → Shade}

private lemma plain (hw : ∀ i, 0 ≤ w i) (h : Split G s f) (a : Shade) :
    ∑ i ∈ cell s f (· = a), w i ≤ cost V G w (cell s f (· = a)) := by
  rw [← Finset.sum_coe_sort]
  apply Layer.free V _ _ (fun _ => hw _)
  intro i j k e
  obtain ⟨hi, x⟩ := Finset.mem_filter.mp i.property
  obtain ⟨hj, y⟩ := Finset.mem_filter.mp j.property
  obtain ⟨hk, z⟩ := Finset.mem_filter.mp k.property
  rcases h hi hj hk e with p | p
  · exact ⟨Subtype.ext p.1, Subtype.ext p.2⟩
  rw [x, y, z] at p
  cases a <;> simp [allowed] at p

private def color : Shade → Fin 3
  | line i => i
  | _ => 0

private lemma lines (hw : ∀ i, 0 ≤ w i) (h : Split G s f) :
    capacity C3 / 3 * (∑ i ∈ cell s f onLine, w i) ≤ cost V G w (cell s f onLine) := by
  let t := cell s f onLine
  let u (c : Fin 3) := t.filter fun i => color (f i) = c
  let v (c : Fin 3) := ∑ i ∈ u c, w i
  have eq (c) : u c = cell s f (· = line c) := by
    ext i
    unfold u t cell
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    unfold onLine
    cases f i <;> simp [color]
  have mass : (∑ i ∈ t, w i) = ∑ c, v c :=
    (Finset.sum_fiberwise _ (fun i => color (f i)) _).symm
  rw [mass]
  refine (Layer.average V v (fun _ => Finset.sum_nonneg fun _ _ => hw _)).trans
    (quotient V _ _ ternary t u v hw (fun _ => Finset.filter_subset _ _) ?_ ?_)
  · intro a b c i j k hi hj hk e
    rw [eq] at hi hj hk
    obtain ⟨hi, x⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, y⟩ := Finset.mem_filter.mp hj
    obtain ⟨hk, z⟩ := Finset.mem_filter.mp hk
    rcases h hi hj hk e with ⟨rfl, rfl⟩ | p
    · cases x.symm.trans y
      cases x.symm.trans z
      exact C3_diag _
    rw [x, y, z] at p
    exact (show ∀ i j k, allowed (line i) (line j) (line k) → C3 i j k by
      unfold C3; decide) _ _ _ p
  intro c
  unfold v
  rw [eq]
  exact plain V hw h _

private lemma split (hw : ∀ i, 0 ≤ w i) (g : Symm G) (h : Split G s f) :
    S V ((∑ i ∈ cell s f (· = isolated), w i) + capacity C3 / 3 *
      (∑ i ∈ cell s f onLine, w i)) (∑ i ∈ cell s f (· = Shade.single), w i) ≤ cost V G w s := by
  let d := cell s f (· ≠ Shade.single)
  have left : cell s f (· = isolated) ⊆ d :=
    Finset.monotone_filter_right _ fun i _ p => by rw [p]; decide
  have right : cell s f onLine ⊆ d := Finset.monotone_filter_right _ fun _ _ p => p.1
  have sep {p q : Shade → Prop} [DecidablePred p] [DecidablePred q] (e : ∀ a b c, p a → p b → q c →
      (a = c ∨ allowed a b c) → False) : Apart G (cell s f p) (cell s f p) (cell s f q) := by
    intro i j k hi hj hk z
    obtain ⟨hi, x⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, y⟩ := Finset.mem_filter.mp hj
    obtain ⟨hk, u⟩ := Finset.mem_filter.mp hk
    exact e _ _ _ x y u ((h hi hj hk z).imp_left fun p => congrArg f (p.1.trans p.2))
  have combined := sum_cost V hw left right g
    (sep (by rintro _ _ (_|_|i) rfl rfl <;> simp [allowed, onLine]))
    (sep (by rintro (_|_|i) (_|_|j) _ a b rfl <;> simp [allowed, onLine] at a b ⊢))
  refine le_trans ?_ (ordered_cost V hw (show d ⊆ s from Finset.filter_subset _ _)
    (show cell s f (· = Shade.single) ⊆ s from Finset.filter_subset _ _) g
    (sep (by rintro _ _ (_|_|i) rfl rfl <;> simp [allowed])))
  apply ordered.mono V (fun i => by fin_cases i <;> apply cost_nonneg)
  intro i
  fin_cases i
  · exact (add_le_add (plain V hw h isolated) (lines V hw h)).trans combined
  · exact plain V hw h Shade.single

/-- A fraction 45/84 is isolated, 12/84 lies on triples and 27/84
goes to the singleton side. -/
def value := S V (15 / 28 + capacity C3 / 21) (9 / 28)

theorem bound (hw : ∀ i, 0 ≤ w i) (g : Symm G) {F : Frame → β → Shade}
    (h : ∀ r, Split G s (F r)) (perm : ∀ i ∈ s, ∃ e : Frame ≃ Frame, ∀ r, F r i = tag (e r)) :
    value V * (∑ i ∈ s, w i) ≤ cost V G w s := by
  let u := ∑ i ∈ s, w i
  let mass (p : Shade → Prop) [DecidablePred p] (r : Frame) :=
    ∑ i ∈ cell s (F r) p, w i
  have mean (p : Shade → Prop) [DecidablePred p] :
      𝔼 r, mass p r = ((Finset.univ.filter fun v => p (tag v)).card : ℝ) / 168 * u := by
    simp only [mass, cell, Finset.sum_filter]
    rw [Finset.expect_sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨e, he⟩ := perm i hi
    refine (Fintype.expect_equiv e _ (fun v => if p (tag v) then w i else 0)
      (fun r => by rw [he])).trans ?_
    rw [Finset.expect_eq_sum_div_card, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, counts.1]
    push_cast
    ring
  let W (r : Frame) : Fin 2 → ℝ :=
    ![mass (· = isolated) r + capacity C3 / 3 * mass onLine r, mass (· = Shade.single) r]
  have hW (r i) : 0 ≤ W r i := by
    have hp (p : Shade → Prop) [DecidablePred p] : 0 ≤ mass p r :=
      Finset.sum_nonneg fun _ _ => hw _
    fin_cases i
    · exact add_nonneg (hp _) (mul_nonneg
        (div_nonneg (zero_le_one.trans (one_le_capacity C3_diag)) (by norm_num)) (hp _))
    · exact hp _
  have eq : (fun i => 𝔼 r, W r i) =
      fun i => u * ![15 / 28 + capacity C3 / 21, (9 / 28 : ℝ)] i := by
    funext i
    fin_cases i
    · change 𝔼 r, (mass (· = isolated) r + capacity C3 / 3 * mass onLine r) = _
      rw [Finset.expect_add_distrib, ← Finset.mul_expect, mean, mean, counts.2.2.1, counts.2.2.2]
      norm_num
      ring
    · change 𝔼 r, mass (· = Shade.single) r = _
      rw [mean, counts.2.1]
      norm_num
      ring
  have b := price_mean V ordered W hW
  rw [eq, ordered.scale V _ (show 0 ≤ u from Finset.sum_nonneg fun _ _ => hw _)] at b
  rw [mul_comm]
  exact b.trans ((mean_le fun r => split V hw g (h r)).trans (Fintype.expect_const _).le)

end Shannon.Layer.Active.Orbit

/-!
## Reading a proper triple in one frame

The two outside axes are a common axis and the exceptional axis of
the next word. The three upper spaces give the same hull after we
adjoin both axes. Thus the same labels work in all three readings.
-/

namespace Shannon.Layer.Active.Chart
open Tensor Target Flags Orbit
open scoped Classical

variable {E β : Type} [AddCommGroup E] [Module F E] [Finite E]
    {G : Model β} {L : β → Flag E} {s : Finset β} {K : Space E} {C : Chart E β}
    {i j k : β} {w : β → ℝ} {V : Global cap}

/-- The shade is independent of the order chosen for the outside pair. -/
private def Sees (C : Chart E β) (K : Space E) (r : Frame) (i : β) (x : Shade) :=
  ∀ a b, C.outside K i = {a, b} →
    Orbit.basis (C.label K i r a) (C.label K i r b) (C.label K i r (C.tip i)) ∧
    x = shade (C.label K i r a) (C.label K i r b) (C.label K i r (C.tip i))

private lemma Fits.sees (h : C.Fits G L s K) (f : System 0 G L s)
    (hi : i ∈ s) (c : C.Count s K 2) :
    ∃ u : Frame ≃ Frame, ∀ r, Sees C K r i (tag (u r)) := by
  obtain ⟨a, b, ne, e⟩ := Finset.card_eq_two.mp (c hi)
  obtain ⟨u, hu⟩ := h.frame f hi ne e
  refine ⟨u, fun r x y xy => ?_⟩
  obtain ⟨p, q, t⟩ := Prod.mk.inj (hu r) |>.imp_right Prod.mk.inj
  have hy : x ≠ y := by rintro rfl; simpa [xy] using c hi
  have ax : x = a ∨ x = b := by simpa [e] using (show x ∈ C.outside K i by simp [xy])
  have ay : y = a ∨ y = b := by simpa [e] using (show y ∈ C.outside K i by simp [xy])
  rcases ax with rfl | rfl <;> rcases ay with rfl | rfl <;> try contradiction
  · rw [p, q, t]
    exact ⟨transpose _, rfl⟩
  · rw [p, q, t, Orbit.swap]
    have rev : ∀ x y z, Orbit.basis x y z → Orbit.basis y x z := by decide +kernel
    exact ⟨rev _ _ _ (transpose _), rfl⟩

private lemma Fits.common (h : C.Fits G L s K) (f : System 0 G L s) (g : Symm G)
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (e : G.H i j k)
    (ne : i ≠ j) (p : C.Cycle i j k) (c : C.Count s K 2) :
    ∃ d, C.outside K i = {d, C.tip j} ∧ C.outside K j = {d, C.tip k} ∧
      C.outside K k = {d, C.tip i} := by
  have a := h.added hi hj (distinct f hi hj hk e ne) (h.tip hj).1 p.1.1
  have b := h.added hj hk ((proper f hj hk hi (g.rot e)).resolve_left
    (fun q => ne (q.1.trans q.2).symm)) (h.tip hk).1 p.2.1.1
  have u := h.added hk hi ((proper f hk hi hj (g.rot (g.rot e))).resolve_left
    (fun q => ne q.2)) (h.tip hi).1 p.2.2.1
  obtain ⟨x, y, n, eq⟩ := Finset.card_eq_two.mp (c hi)
  have ex : ∃ d, d ≠ C.tip j ∧ C.outside K i = {d, C.tip j} := by
    rw [eq, Finset.mem_insert, Finset.mem_singleton] at a
    rcases a with rfl | rfl
    · exact ⟨y, n.symm, eq.trans (Finset.pair_comm _ _)⟩
    · exact ⟨x, n, eq⟩
  obtain ⟨d, nd, ed⟩ := ex
  have move {i j k : β} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s)
      (e : G.H i j k) (p : C.Step i j k) (q : C.Step j k i)
      (m : C.tip k ∈ C.outside K j) (hd : d ∈ C.outside K i) (nd : d ≠ C.tip j) :
      d ≠ C.tip k ∧ C.outside K j = {d, C.tip k} := by
    obtain ⟨t, z, v⟩ := Finset.mem_filter.mp hd
    have nk : d ≠ C.tip k := by rintro rfl; exact z q.2
    refine ⟨nk, (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
      ⟨?_, Finset.singleton_subset_iff.mpr m⟩)
      (by rw [c hj]; simp [nk])).symm⟩
    rw [h.shared (distinct f) g hi hj hk e] at v
    refine Finset.mem_filter.mpr ⟨t, fun he => ?_, v⟩
    have l : C.U j ≤ (C.p d).ker :=
      p.1.trans (adjoin_le (C.zero i d t z) (by
        change C.p d (C.e (C.tip j)) = 0
        rw [C.dual _ t _ (h.tip hj).1, ite_eq_right nd]))
    have w : C.p d (C.e d) = 0 := l he
    simp [C.dual d t d t] at w
  obtain ⟨nz, ez⟩ := move hi hj hk e p.1 p.2.1 b (by simp [ed]) nd
  exact ⟨d, ed, ez, (move hj hk hi (g.rot e) p.2.1 p.2.2 u (by simp [ez]) nz).2⟩

private lemma Fits.triple (h : C.Fits G L s K) (f : System 0 G L s) (g : Symm G)
    (c : C.Count s K 2) {r : Frame} {x y z : Shade}
    (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (e : G.H i j k) (ne : i ≠ j)
    (p : C.Cycle i j k) (u : Sees C K r i x) (v : Sees C K r j y) (w : Sees C K r k z) :
    allowed x y z := by
  obtain ⟨d, a, b, m⟩ := h.common f g hi hj hk e ne p c
  have le {i j k : β} (p : C.Step i j k) (q : C.Step j k i)
      (a : C.outside K i = {d, C.tip j}) (b : C.outside K j = {d, C.tip k}) :
      C.hull K j ≤ C.hull K i := by
    rw [Finset.pair_comm] at a b
    rw [hull_pair a, hull_pair b]
    exact sup_le_sup_right (adjoin_le p.1 (Submodule.mem_sup_left q.2)) _
  have t := le p.1 p.2.1 a b
  have l := le p.2.1 p.2.2 b m
  have s := le p.2.2 p.1 m a
  have eqj : C.label K j r = C.label K i r := by unfold label; rw [le_antisymm t (s.trans l)]
  have eqk : C.label K k r = C.label K i r := by unfold label; rw [le_antisymm (l.trans t) s]
  obtain ⟨ax, rfl⟩ := u _ _ a
  obtain ⟨ay, rfl⟩ := v _ _ b
  obtain ⟨az, rfl⟩ := w _ _ m
  rw [eqj] at ay ⊢
  rw [eqk] at az ⊢
  exact Orbit.reverse _ _ _ (Orbit.cycle _ _ _ _ ax az ay)

theorem Fits.orbit (h : C.Fits G L s K) (f : System 0 G L s) (g : Symm G)
    (hw : ∀ i, 0 ≤ w i) (c : C.Count s K 2) :
    Orbit.value V * (∑ i ∈ s, w i) ≤ cost V G w s := by
  choose! u hu using fun i hi => h.sees f (i := i) hi c
  refine Orbit.bound V hw g (F := fun r i => tag (u i r)) ?_
    (fun i _ => ⟨u i, fun _ => rfl⟩)
  intro r i j k hi hj hk e
  rcases proper f hi hj hk e with eq | v
  · exact .inl eq
  have ne : i ≠ j := by rintro rfl; exact v le_rfl
  right
  rcases h.cycle hi hj hk e ne with p | p
  · exact h.triple f g c hi hj hk e ne p (hu i hi r) (hu j hj r) (hu k hk r)
  · have nk := (proper f hk hi hj (g.rot (g.rot e))).resolve_left fun q => ne q.2
    exact Orbit.reverse _ _ _ (h.triple f g c hi hk hj (g.swap (g.rot (g.rot e)))
      (by rintro rfl; exact nk le_rfl) p (hu i hi r) (hu k hk r) (hu j hj r))

end Shannon.Layer.Active.Chart
