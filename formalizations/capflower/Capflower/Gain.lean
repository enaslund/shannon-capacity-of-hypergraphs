module

public import Shannon.Seven
public import Shannon.TritSlope
public import Shannon.RegionNode

@[expose] public section

/-!
# A uniform loss for finite codes

In a product of k capset coordinates with an arbitrary graph Y, suppose
an independent set meets each of the 3^k fibers in m points. Keep all
points off the zero fiber and use the whole graph Y at zero. Split the
nonzero prefixes into two classes that separate every opposite pair.
A mixed line must meet all three classes, so we can use the ternary
supporting line at zero exceptional weight.
-/

noncomputable section
namespace Shannon.Capflower.Gain
open Tensor Target Seven Axial Region
open scoped Fin.CommRing

abbrev Prefix (k : ℕ) := Fin k → Fin 3

variable {k : ℕ}

private def side (x : Prefix k) : Fin 3 :=
  let e := Fintype.equivFin (Prefix k)
  if x = 0 then 2 else if e x < e (-x) then 0 else 1

private lemma opposite (x : Prefix k) : C3 (side x) (side (-x)) 2 := by
  let e := Fintype.equivFin (Prefix k)
  by_cases h : x = 0
  · simp [side,h]; rfl
  have ne : e x ≠ e (-x) := by
    intro he
    apply h
    funext i
    exact (show ∀ t : Fin 3, t = -t → t = 0 by decide) _ (congrFun (e.injective he) i)
  rcases ne.lt_or_gt with d|d
  · simp [side,h,show e x < e (-x) from d,not_lt.mpr d.le,e]
    rfl
  · simp [side,h,show e (-x) < e x from d,not_lt.mpr d.le,e]
    rfl

@[simp] private lemma zero_iff (x : Prefix k) : side x = 2 ↔ x = 0 := by
  simp only [side]
  split_ifs <;> simp_all

private lemma side_line {x y z : Prefix k} (h : x+y+z = 0)
    (same : x ≠ 0 → y ≠ 0 → z ≠ 0 → x = y ∧ y = z) :
    C3 (side x) (side y) (side z) := by
  by_cases hx : x = 0
  · subst x
    rw [zero_add] at h
    rw [eq_neg_of_add_eq_zero_left h, (zero_iff _).mpr rfl]
    exact (show ∀ a b : Fin 3, C3 a b 2 → C3 2 b a by unfold C3; decide) _ _ (opposite z)
  by_cases hy : y = 0
  · subst y
    rw [add_zero] at h
    rw [eq_neg_of_add_eq_zero_left h, (zero_iff _).mpr rfl]
    exact (show ∀ a b : Fin 3, C3 a b 2 → C3 b 2 a by unfold C3; decide) _ _ (opposite z)
  by_cases hz : z = 0
  · subst z
    rw [add_zero] at h
    rw [eq_neg_of_add_eq_zero_right h, (zero_iff _).mpr rfl]
    exact opposite x
  obtain ⟨rfl,rfl⟩ := same hx hy hz
  exact C3_diag _

/-- We use the zero tilt of the capset supporting line. Only positivity is needed. -/
theorem slope (V : Global cap) :
    ∃ d : ℝ, 0 < d ∧ ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 < a+b → 0 < c →
      a+b+d*c ≤ K V a b c := by
  obtain ⟨q,hq,hq',_,hp⟩ := Layer.point_max V
  have hq₀ : 0 ≤ q := by linarith
  obtain ⟨u,hu⟩ := Contact.exists_at V (by norm_num : (0:ℝ) < 0.82) (by norm_num)
  have h := Wave.retained_pos u hq₀ hq'
  have hg := zero_lt_one.trans_le (one_le_capacity C3_diag)
  refine ⟨Wave.slope (Wave.retained (rate V) (Wave.score V q) u.v),?_,?_⟩
  · unfold Wave.slope
    positivity
  intro a b c ha hb hab hc
  simpa using Wave.tilted 0 hu hq₀ hq' (hp q le_rfl) ha hb hab hc

private abbrev Class (k : ℕ) (i : Fin 3) := {x : Prefix k // side x = i}

private lemma has_class (hk : 0 < k) (i : Fin 3) (hi : i ≠ 2) : Nonempty (Class k i) := by
  let x : Prefix k := fun _ => 1
  have hx : side x ≠ 2 := fun h => (by decide : (1 : Fin 3) ≠ 0) (congrFun ((zero_iff x).mp h) ⟨0,hk⟩)
  have H : ∀ a b i : Fin 3, C3 a b 2 → a ≠ 2 → i ≠ 2 → a = i ∨ b = i := by unfold C3; decide
  rcases H _ _ _ (opposite x) hx hi with e|e
  · exact ⟨x,e⟩
  · exact ⟨-x,e⟩

private lemma count (k : ℕ) :
    (Fintype.card (Class k 0) : ℝ) + Fintype.card (Class k 1) = 3^k - 1 := by
  have e := Fintype.card_congr (Equiv.sigmaFiberEquiv (side (k := k)))
  have h : Fintype.card (Class k 2) = 1 := by simp [Class]
  rw [Fintype.card_sigma, Fin.sum_univ_three,h] at e
  simp only [Prefix,Fintype.card_fun,Fintype.card_fin] at e
  rw [eq_sub_iff_add_eq]
  exact_mod_cast e

variable (V : Global cap) (Y : Graph) {ι : Type} [Fintype ι] [Nonempty ι]
  (f : Prefix k → ι → Y.val.Letter)

/-- The points (x, f x i) form an independent family, with an equal number over each x. -/
def Independent :=
  ∀ x y z i j l, x+y+z = 0 → Y.val.H (f x i) (f y j) (f z l) →
    x = y ∧ y = z ∧ i = j ∧ j = l

private def part (i : Fin 3) (x : Prefix k × Y.val.Letter) :=
  side x.1 = i ∧ (x.1 ≠ 0 → ∃ j, f x.1 j = x.2)

private lemma arm (hk : 0 < k) (hy : ∀ a, Y.val.mass a = 1)
    (hf : Independent Y f) (i : Fin 3) (hi : i ≠ 2) :
    Has V (host (Signed.product (power k) Y)) (part Y f i)
      (Fintype.card (Class k i) * (Fintype.card ι : ℝ)) := by
  have := has_class hk i hi
  let L := Class k i × ι
  let G : Graph := ⟨⟨L, fun x y z => x = y ∧ y = z, fun _ => ⟨rfl,rfl⟩, fun _ => 1⟩,
    Classical.arbitrary L,one_pos⟩
  refine ⟨by positivity, G, ?_, ⟨fun x => (x.1.val, f x.1.val x.2),
    fun x => ⟨x.1.property,fun _ => ⟨_,rfl⟩⟩,?_,?_⟩⟩
  · have h : IsCode G.val.H (fun i : L => fun _ : Fin 1 => i) := fun _ _ _ e => e 0
    simpa [G,L] using V.code_bound _ (by decide : 0 < 1) _ h
  · rintro ⟨⟨x,_⟩,j⟩ ⟨⟨y,_⟩,l⟩ ⟨⟨z,_⟩,m⟩ ⟨a,b⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hf x y z j l m (funext a) b
    exact ⟨rfl,rfl⟩
  · intro x
    change ((1 * Y.val.mass _ : NNReal) : ℝ) = ↑(1 : NNReal)
    rw [hy, one_mul]

private lemma project (hk : 0 < k) (hy : ∀ a, Y.val.mass a = 1) (hf : Independent Y f) :
    K V (Fintype.card (Class k 0) * (Fintype.card ι : ℝ))
      (Fintype.card (Class k 1) * (Fintype.card ι : ℝ)) (V.val Y) ≤
      capacity C3 ^ k * V.val Y := by
  let P := Signed.product (power k) Y
  apply le_trans _ (mul_le_mul_of_nonneg_right (power_bound V k) (V.pos Y).le)
  rw [← V.multiply _ _ P rfl]
  refine Region.quotient (D := host P) ternary (P := part Y f) ?_ P id ?_
    (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ => rfl)
  · intro i
    fin_cases i
    · exact arm V Y f hk hy hf 0 (by decide)
    · exact arm V Y f hk hy hf 1 (by decide)
    · refine ⟨V.pos Y,Y,le_rfl,⟨fun a => ((0 : Prefix k),a),fun a => ⟨(zero_iff _).mpr rfl,
        fun h => (h rfl).elim⟩,fun _ _ _ h => h.2,?_⟩⟩
      intro a
      change ((1 * Y.val.mass a : NNReal) : ℝ) = _
      rw [one_mul]
  · rintro i j l ⟨x,a⟩ ⟨y,b⟩ ⟨z,c⟩ ⟨rfl,u⟩ ⟨rfl,v⟩ ⟨rfl,w⟩ ⟨h₁,h₂⟩
    apply side_line (funext h₁)
    intro hx hy hz
    dsimp only at u v w
    obtain ⟨i,rfl⟩ := u hx
    obtain ⟨j,rfl⟩ := v hy
    obtain ⟨l,rfl⟩ := w hz
    have h := hf x y z i j l (funext h₁) h₂
    exact ⟨h.1,h.2.1⟩

/-- The nonzero fibers keep their cardinalities and the zero fiber gets value d V(Y). -/
theorem bound (hk : 0 < k) (hy : ∀ a, Y.val.mass a = 1) (hf : Independent Y f)
    {d : ℝ} (hd : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 < a+b → 0 < c →
      a+b+d*c ≤ K V a b c) :
    (3^k-1) * (Fintype.card ι : ℝ) ≤ (capacity C3 ^ k-d) * V.val Y := by
  have := has_class hk 0 (by decide)
  have e := project V Y f hk hy hf
  have h := (hd (by positivity) (by positivity) (by positivity) (V.pos Y)).trans e
  rw [← add_mul, count] at h
  linarith only [h]

end Shannon.Capflower.Gain
