module

public import Capflower.Joint
public import Shannon.ParityCost
public import Shannon.SeedBound

@[expose] public section

/-!
# A strict comparison with the reflected line

The ten intersecting triples on six points give S(1,t)⁶ ≥ S(1,10t³).
Three steps starting at t = 1/3 reach a point where the initial slope
estimate suffices. With t = 1/Γ ≥ 1/3 this strengthens the quartic bound.
-/

noncomputable section
namespace Shannon.Capflower
open Target Tensor Schedule

variable {T : Graph} (V : Global T)

private def triples := merge true (Seeds.row [] [0]) (Seeds.row [] Seeds.third)

private lemma masks : Seeds.Projects 6 triples :=
  Seeds.check_sound (by decide) (by decide +kernel)

/-- The empty word and ten binary words of weight three. -/
private lemma six {x : ℝ} (hx : 0 < x) :
    S V (x^6) (10*x^3) ≤ S V x 1 ^ 6 := by
  let w := cubeWeight 6 (fun _ => x)
  have hp : ∀ i, 0 < w i := cube_pos _ _ (fun _ => hx)
  have vals (a : ℕ) : w a = x^(zeros 6 a).card := by simp [w,cubeWeight]
  have e : priced V w triples (S V (x^6) (10*x^3)) := by
    have p := price_row V [0] hp (by decide) (by decide)
    have q := price_row V Seeds.third hp (by decide) (by decide)
    have a : ([0].map w).sum = x^6 := by simp [vals]; rfl
    have b : (Seeds.third.map w).sum = 10*x^3 := by
      have hh : Seeds.third.map (fun m => (zeros 6 m).card) = List.replicate 10 3 := by decide
      have hw : w = (fun n => x^n) ∘ fun m => (zeros 6 m).card := funext vals
      rw [hw,← List.map_map,hh,List.map_replicate,List.sum_replicate,nsmul_eq_mul,Nat.cast_ofNat]
    rw [a] at p
    rw [b] at q
    exact p.ordered q
  simpa [← Target.section_one] using e.cube (fun _ => hx) masks

private lemma step {t : ℝ} (ht : 0 < t) : S V 1 (10*t^3) ≤ S V 1 t ^ 6 := by
  have h := mul_le_mul_of_nonneg_left (six V (inv_pos.mpr ht)) (pow_pos ht 6).le
  rw [S_scale V 1 t zero_le_one ht,one_div,mul_pow]
  refine le_trans ?_ h
  rw [S, S, ← ordered.scale V _ (pow_pos ht 6).le]
  apply le_of_eq
  congr 1
  funext i
  fin_cases i <;> simp <;> field_simp

theorem six_site_gap : (729/728 : ℝ)^2 < S V 1 (1/3) := by
  let f (t : ℝ) := 10*t^3
  let a := f (1/3)
  let b := f a
  let c := f b
  have iter {s t : ℝ} (hs : 0 < s) (h : S V 1 s ≤ t) : S V 1 (f s) ≤ t^6 :=
    (step V hs).trans (pow_le_pow_left₀ (ordered.nonneg V _) h 6)
  have h : S V 1 c ≤ ((S V 1 (1/3) ^ 6) ^ 6) ^ 6 :=
    iter (by unfold b a f; positivity) (iter (by unfold a f; positivity) (step V (by norm_num)))
  have h₀ : c + 1 / 2 ≤ S V 1 c :=
    (add_le_add le_rfl (one_div_le_one_div_of_le (Parity.width_pos V)
      (Parity.width_bounds V).2)).trans (Parity.slope_lower V zero_le_one (by unfold c b a f; positivity))
  by_contra! e
  have d := pow_le_pow_left₀ (show 0 ≤ S V 1 (1/3) from ordered.nonneg V _) e 6
  have z := (h₀.trans h).trans
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) d 6) 6)
  norm_num [a,b,c,f] at z

end Shannon.Capflower

namespace Shannon
open Tensor Target Capflower
local notation "Θ" => capacity

/-- A uniform improvement on the weight of the all-zero codeword. -/
theorem sunflower_weighted_gap {t : ℝ} (ht : 0 < t) (h : t ≤ 3) :
    (729/728 : ℝ)^2 * t < weightedCapacity S2 ![t,1] := by
  have pos : ∃ i, 0 < (![t,1] : Fin 2 → ℝ) i := ⟨0,ht⟩
  obtain ⟨V⟩ := global_exists (ordered.graph _ pos)
  change _ < weightedCapacity ordered.H ![t,1]
  rw [weighted_eq ordered pos (by intro i; fin_cases i <;> simp [ht.le]) V]
  refine (mul_lt_mul_of_pos_right (six_site_gap V) ht).trans_le ?_
  rw [mul_comm, S, ← ordered.scale V _ ht.le]
  apply ordered.mono
  · intro i; fin_cases i <;> simp [ht.le]
  intro i
  fin_cases i <;> simp
  linarith

/-- The quartic and the ten triples improve the reflected-line estimate by a fixed factor. -/
theorem capflower_square :
    729 * Θ C3 < 728 * Θ CF ^ 2 := by
  have hg := zero_lt_one.trans_le (one_le_capacity C3_diag)
  have h3 : Θ C3 ≤ 3 := by
    obtain ⟨V⟩ := global_exists cap
    exact (cap_le V).trans (cap_upper V)
  have h := (mul_lt_mul_of_pos_left (sunflower_weighted_gap hg h3) hg).trans_le
    capflower_weighted_quartic
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  linarith only [h]

end Shannon
