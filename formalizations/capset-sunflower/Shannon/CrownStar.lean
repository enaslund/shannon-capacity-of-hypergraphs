module

public import Shannon.CrownSum
public import Shannon.RegionTensor

@[expose] public section

/-!
# Pricing a star

A proper reading of a star cannot repeat a leaf. For two leaves use
ten cells of the star times two unit ordered digits. Further leaves
can be added one at a time as singletons.
-/

noncomputable section
namespace Shannon.Layer.Crown
open Tensor Target Region
open scoped Classical NNReal

variable {V : Global cap} (u v : Axial.Contact V) {z d : ℝ}

lemma scale (V : Global cap) {r : ℝ} (hr : 0 ≤ r) (a b : ℝ) :
    S V (r * a) (r * b) = r * S V a b := by
  rw [S, S, ← ordered.scale V _ hr]
  congr 1; ext i; fin_cases i <;> rfl

def pair (z d : ℝ) :=
  S V (S V (S V (z * u.y + d * (u.x * v.x)) (d * (u.y * v.x) + d * u.x))
    (d * (u.x * v.y) + d * u.y)) (d * (u.y * v.y))

private def rule (a b c : Fin 3) : Bool :=
  (a == b && b == c) || ((a == 0 || a != b) && (b == 0 || b != c) && (c == 0 || c != a))

private def wedge : Model (Fin 3) := ⟨fun a b c => rule a b c, by decide⟩

private abbrev Cell := Fin 3 × Fin 2 × Fin 2
private def cells (z d : ℝ) : Host Cell :=
  ⟨fun x y t => rule x.1 y.1 t.1 ∧ S2 x.2.1 y.2.1 t.2.1 ∧ S2 x.2.2 y.2.2 t.2.2,
    fun i => ![z, d, d] i.1 * (![u.x, u.y] i.2.1 * ![v.x, v.y] i.2.2)⟩

private def pattern (z d : ℝ) : Pattern (cells u v z d) Cell where
  part i x := x = i
  reads i j k := rule i.1 j.1 k.1 &&
    i.2.1.val + j.2.1.val + k.2.1.val != 2 && i.2.2.val + j.2.2.val + k.2.2.val != 2
  test := by
    rintro i j k _ _ _ rfl rfl rfl ⟨h, p, q⟩
    simp only [Bool.and_eq_true]
    exact ⟨⟨h, bne_iff_ne.mpr p⟩, bne_iff_ne.mpr q⟩

private lemma ten (hz : 0 < z) (hd : 0 < d) :
    pair u v z d ≤ wedge.price V ![z, d, d] := by
  let F := pattern u v z d
  have pos (i) : 0 < (![z, d, d] : Fin 3 → ℝ) i := by fin_cases i <;> assumption
  have bit (s : Axial.Contact V) (i) : 0 < (![s.x, s.y] : Fin 2 → ℝ) i := by
    fin_cases i; exact s.xp; exact s.yp
  have each (a b c) := F.leaf (V := V) (a, b, c) (point (x := (a, b, c)) rfl
    (mul_pos (pos a) (mul_pos (bit u b) (bit v c))) rfl)
  have two (a b) := (each a b 0).join (each a b 1) true (by
    unfold Pattern.fits
    simp [F, pattern, rule])
  have e (a b) : S V (![z, d, d] a * (![u.x, u.y] b * v.x)) (![z, d, d] a * (![u.x, u.y] b * v.y)) =
      ![z, d, d] a * ![u.x, u.y] b := by
    rw [scale V (pos a).le, scale V (bit u b).le, v.unit, mul_one]
  have x := two 0 1
  have y := two 2 0
  have t := two 2 1
  simp at x y t
  have e₁ : S V (z * (u.y * v.x)) (z * (u.y * v.y)) = z * u.y := e 0 1
  have e₂ : S V (d * (u.x * v.x)) (d * (u.x * v.y)) = d * u.x := e 2 0
  have e₃ : S V (d * (u.y * v.x)) (d * (u.y * v.y)) = d * u.y := e 2 1
  rw [e₁] at x
  rw [e₂] at y
  rw [e₃] at t
  have l := x.join (each 1 0 0) false
    (by unfold Pattern.fits; dsimp only [F, pattern]; decide +kernel)
  have m := (each 1 1 0).join y false
    (by unfold Pattern.fits; dsimp only [F, pattern]; decide +kernel)
  have r := (each 1 0 1).join t false
    (by unfold Pattern.fits; dsimp only [F, pattern]; decide +kernel)
  have a := l.join m true (by unfold Pattern.fits; dsimp only [F, pattern]; decide +kernel)
  have b := a.join r true (by unfold Pattern.fits; dsimp only [F, pattern]; decide +kernel)
  have c := b.join (each 1 1 1) true
    (by unfold Pattern.fits; dsimp only [F, pattern]; decide +kernel)
  let A := wedge.graph ![z, d, d] ⟨0, hz⟩
  let B := ordered.graph ![u.x, u.y] ⟨0, u.xp⟩
  let C := ordered.graph ![v.x, v.y] ⟨0, v.xp⟩
  have bound : pair u v z d ≤ V.val (Signed.product A (Signed.product B C)) := by
    refine Has.bound c _ id (fun _ _ _ _ _ _ e => e) ?_
    intro i _
    change (((![z, d, d] i.1).toNNReal * ((![u.x, u.y] i.2.1).toNNReal *
      (![v.x, v.y] i.2.2).toNNReal) : ℝ≥0) : ℝ) = _
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (pos i.1).le,
      Real.coe_toNNReal _ (bit u i.2.1).le, Real.coe_toNNReal _ (bit v i.2.2).le]
    rfl
  rw [V.multiply A (Signed.product B C) (Signed.product A (Signed.product B C)) rfl,
    V.multiply B C (Signed.product B C) rfl] at bound
  have hb : V.val B = 1 := (ordered.eq V ⟨0, u.xp⟩).symm.trans u.unit
  have hc : V.val C = 1 := (ordered.eq V ⟨0, v.xp⟩).symm.trans v.unit
  rw [hb, hc, one_mul, mul_one] at bound
  rwa [wedge.eq V ⟨0, hz⟩]

def price (z d : ℝ) : ℕ → ℝ
  | 0 => z
  | 1 => S V z d
  | 2 => max (S V z d) (pair u v z d)
  | n + 3 => S V (price z d (n + 2)) d

lemma price_mono (z d : ℝ) : Monotone (price u v z d) := by
  apply monotone_nat_of_le_succ
  intro n
  match n with
  | 0 => exact ordered.lower V ![z, d] 0
  | 1 => exact le_max_left _ _
  | j + 2 => exact ordered.lower V ![price u v z d (j + 2), d] 0

lemma price_pos (hz : 0 < z) (d : ℝ) (j) : 0 < price u v z d j :=
  hz.trans_le (price_mono u v z d (Nat.zero_le j))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : Point ι → ℝ} {r : ℝ}
    {c : Word ι} {s : Classes ι}

def group (c : Word ι) (s : Classes ι) :=
  (insert (level c) s).image (fun D => (c, D))

private lemma belongs {x : Point ι} :
    x ∈ group c s ↔ x.1 = c ∧ (x.2 = level c ∨ x.2 ∈ s) := by
  obtain ⟨x, d⟩ := x
  simp [group, eq_comm, and_left_comm, and_comm, or_and_right]

private lemma double (hz : 0 < z) (hd : 0 < d) (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (wc : w (c, level c) = r * z)
    (wl : ∀ D ∈ masks c, w (c, D) = r * d)
    (hs : s ⊆ masks c) (e : s.card = 2) :
    r * pair u v z d ≤ cost V (board ι) w (group c s) := by
  obtain ⟨x, y, xy, rfl⟩ := Finset.card_eq_two.mp e
  have xm := hs (show x ∈ ({x, y} : Classes ι) by simp)
  have ym := hs (show y ∈ ({x, y} : Classes ι) by simp)
  let f : Fin 3 → Point ι := ![(c, level c), (c, x), (c, y)]
  have inj : Function.Injective f := by
    have nx := (Finset.ssubset_iff_subset_ne.mp (small xm)).2
    have ny := (Finset.ssubset_iff_subset_ne.mp (small ym)).2
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f, nx, ny, xy, Ne.symm nx, Ne.symm ny, Ne.symm xy]
  have mem (i) : f i ∈ group c {x, y} := by fin_cases i <;> simp [f, belongs]
  have rep {i j} (g : (board ι).H (f i) (f i) (f j)) : i = 0 ∨ i = j := by
    have vm : Valid (f j) := by
      fin_cases j
      · exact .inl rfl
      · exact .inr xm
      · exact .inr ym
    fin_cases i
    · exact .inl rfl
    · exact .inr (inj (repeat_leaf (x := f 1) vm xm g).symm)
    · exact .inr (inj (repeat_leaf (x := f 2) vm ym g).symm)
  refine (mul_le_mul_of_nonneg_left (ten u v hz hd) hr.le).trans ?_
  rw [← wedge.scale V _ hr.le]
  refine quotient V _ w _ _ (fun i => {f i}) _ hw
    (fun i => Finset.singleton_subset_iff.mpr (mem _)) ?_ ?_
  · intro a b c i j k hi hj hk g
    obtain rfl := Finset.mem_singleton.mp hi
    obtain rfl := Finset.mem_singleton.mp hj
    obtain rfl := Finset.mem_singleton.mp hk
    apply (show ∀ a b c, (a = b → a = 0 ∨ a = c) → (b = c → b = 0 ∨ b = a) →
      (c = a → c = 0 ∨ c = b) → rule a b c by decide)
    · rintro rfl; exact rep g
    · rintro rfl; exact rep (symm.rot g)
    · rintro rfl; exact rep (symm.rot (symm.rot g))
  · intro i
    rw [singleton_cost V _ hw]
    fin_cases i
    · exact wc.ge
    · exact (wl _ xm).ge
    · exact (wl _ ym).ge

lemma star_cost (hz : 0 < z) (hd : 0 < d) (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (wc : w (c, level c) = r * z)
    (wl : ∀ D ∈ masks c, w (c, D) = r * d)
    (hs : s ⊆ masks c) :
    r * price u v z d s.card ≤ cost V (board ι) w (group c s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, price, ← wc, ← singleton_cost V (board ι) hw]
    exact cost_mono V _ _ (Finset.singleton_subset_iff.mpr (belongs.mpr ⟨rfl, .inl rfl⟩))
  | @insert D s e ih =>
    have h := ih (Finset.subset_insert D s |>.trans hs)
    have m := hs (Finset.mem_insert_self D s)
    let X := group c (insert D s)
    have sub : group c s ⊆ X := Finset.image_mono _
      (Finset.insert_subset_insert _ (Finset.subset_insert D s))
    rw [Finset.card_insert_of_notMem e]
    by_cases n : s.card = 1
    · have two : (insert D s).card = 2 := by rw [Finset.card_insert_of_notMem e, n]
      rw [n, price, mul_max_of_nonneg _ _ hr.le]
      exact max_le ((n ▸ h : r * price u v z d 1 ≤ _).trans (cost_mono _ _ _ sub))
        (double u v hz hd hr hw wc wl hs two)
    have p : price u v z d (s.card + 1) = S V (price u v z d s.card) d := by
      cases eq : s.card with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => contradiction
        | succ j => rfl
    have ne := (Finset.ssubset_iff_subset_ne.mp (small m)).2
    have sep : Apart (board ι) {(c, D)} {(c, D)} (group c s) := by
      intro i j k hi hj hk g
      rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj] at g
      obtain ⟨a, b⟩ := belongs.mp hk
      have valid : Valid k := by
        rw [Valid, a]
        exact b.imp_right fun t => hs (Finset.mem_insert_of_mem t)
      rw [repeat_leaf (x := (c, D)) valid m g] at b
      exact e (b.resolve_left ne)
    have q := ordered_cost V hw sub (Finset.singleton_subset_iff.mpr
      (belongs.mpr ⟨rfl, .inr (Finset.mem_insert_self D s)⟩)) symm sep
    rw [singleton_cost V _ hw, wl _ m] at q
    rw [p, ← scale V hr.le]
    refine le_trans ?_ q
    apply ordered.mono
    · intro i; fin_cases i
      · exact cost_nonneg _ _ _ _
      · exact (mul_pos hr hd).le
    · intro i; fin_cases i
      · exact h
      · exact le_rfl

end Shannon.Layer.Crown
