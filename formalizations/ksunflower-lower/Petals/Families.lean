module

public import Petals.Capacity
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The growth rate for ordinary set families

The forbidden sunflower here must have distinct members. The upper
bound splits the family into uniform layers. The lower bound repeats
a code in disjoint blocks and leaves the unused sites empty.
-/

@[expose] public section
noncomputable section
namespace Shannon

/-- No k distinct members have a common pairwise intersection. -/
def KSunflowerFree {n : ℕ} (k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ x : Fin k → Finset (Fin n), (∀ i, x i ∈ F) → Function.Injective x →
    ¬ ∃ C, ∀ i j, i ≠ j → x i ∩ x j = C

/-- Maximum size on an n-element ground set, without an antichain condition. -/
def sfNumber (k n : ℕ) : ℕ :=
  sSup {r | ∃ F : Finset (Finset (Fin n)), KSunflowerFree k F ∧ r = F.card}

namespace Petals
open Finset Filter Real Topology

variable {k n m : ℕ}

lemma weak_iff (x : Fin k → Finset (Fin n)) :
    (∀ t, SF k fun i => decide (t ∈ x i)) ↔ ∃ C, ∀ i j, i ≠ j → x i ∩ x j = C := by
  constructor
  · intro h
    refine ⟨univ.filter fun t => ∀ i, t ∈ x i, fun i j ne => ?_⟩
    ext t
    simp only [mem_inter, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hi,hj⟩ => ?_, fun ht => ⟨ht i,ht j⟩⟩
    rcases h t with h|h|⟨a,h⟩
    · simpa using h
    · simpa [hi] using h i
    · have ei : i = a := by simpa [hi] using (h i).symm
      have ej : j = a := by simpa [hj] using (h j).symm
      exact (ne (ei.trans ej.symm)).elim
  rintro ⟨C,h⟩ t
  by_cases ht : ∃ a, t ∈ x a
  · obtain ⟨a,ha⟩ := ht
    by_cases hc : t ∈ C
    · left
      intro i
      by_cases e : i = a
      · simp [e,ha]
      exact decide_eq_true (mem_inter.mp (by rwa [h i a e] : t ∈ x i ∩ x a)).1
    right; right
    refine ⟨a, fun i => ?_⟩
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact ⟨fun hi => by_contradiction fun e =>
        hc ((h i a e) ▸ mem_inter.mpr ⟨hi,ha⟩), fun e => e.symm ▸ ha⟩)
  exact .inr (.inl fun i => decide_eq_false fun hi => ht ⟨i,hi⟩)

private theorem layer_le (hn : 0 < n) (hk : 2 ≤ k)
    {F : Finset (Finset (Fin n))} (hF : KSunflowerFree k F) (r : ℕ) :
    ((F.filter (fun A => A.card = r)).card : ℝ) ≤ thetaSF k ^ n := by
  let B := F.filter fun A => A.card = r
  suffices (Fintype.card B : ℝ) ≤ thetaSF k ^ Fintype.card (Fin n) by
    simpa only [Fintype.card_coe,Fintype.card_fin]
  apply index_bound (α := Fin n) (by simpa) hk (fun (A : B) t => decide (t ∈ A.val))
  intro x h i j
  let y (a) := (x a).val
  obtain ⟨C,hC⟩ := (weak_iff y).mp h
  have hy (a) : y a ∈ F ∧ (y a).card = r := mem_filter.mp (x a).property
  obtain ⟨a,b,e,ne⟩ := Function.not_injective_iff.mp
    (fun hinj => hF y (fun d => (hy d).1) hinj ⟨C,hC⟩ : ¬Function.Injective y)
  have he : y a = C := by simpa [← e] using hC a b ne
  have eq (d) : y a = y d := by
    by_cases hd : a = d
    · rw [hd]
    apply eq_of_subset_of_card_le _ (by rw [(hy a).2,(hy d).2])
    rw [he, ← hC a d hd]
    exact inter_subset_right
  exact Subtype.ext ((eq i).symm.trans (eq j))

private lemma bounded (k n : ℕ) :
    BddAbove {r | ∃ F : Finset (Finset (Fin n)), KSunflowerFree k F ∧ r = F.card} := by
  refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
  rintro _ ⟨F,_,rfl⟩
  exact card_le_univ F

theorem number_upper (hk : 2 ≤ k) (hn : 0 < n) :
    (sfNumber k n : ℝ) ≤ (n+1:ℝ) * thetaSF k ^ n := by
  have e : ∃ F : Finset (Finset (Fin n)), KSunflowerFree k F ∧ sfNumber k n = F.card := by
    apply Nat.sSup_mem _ (bounded k n)
    exact ⟨0,∅,fun x hx => by simpa using hx ⟨0, by omega⟩,rfl⟩
  obtain ⟨F,hF,he⟩ := e
  have hmap : Set.MapsTo card (F : Set (Finset (Fin n))) (range (n+1)) := fun A _ =>
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ A))
  rw [he,card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
  exact (sum_le_sum fun r _ => layer_le hn hk hF r).trans_eq (by simp)

/-- Put copies of a code on disjoint sets of m sites. -/
theorem number_lower (hk : 2 ≤ k) {A : Finset (Word m)} (hA : SFCode k A) (n : ℕ) :
    A.card ^ (n / m) ≤ sfNumber k n := by
  classical
  let q := n / m
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin q × Fin m) ≤ Fintype.card (Fin n) by
      simpa using Nat.div_mul_le_self n m)
  let S (x : Fin q → A) := univ.filter
    (fun t => Function.extend e (fun p => (x p.1).val p.2) (fun _ => false) t = true)
  have read (x : Fin q → A) (i j) : e (i,j) ∈ S x ↔ (x i).val j = true := by
    simp [S,e.injective.extend_apply]
  have inj : Function.Injective S := by
    intro x y h
    funext i
    exact Subtype.ext (funext fun j => Bool.eq_iff_iff.mpr (by rw [← read,← read,h]))
  have hf : KSunflowerFree k (univ.image S) := by
    intro s hs hi hc
    choose x hx using fun i => (mem_image.mp (hs i)).imp fun _ h => h.2
    have hw := (weak_iff s).mpr hc
    have he (a b) : x a = x b := by
      funext i
      apply Subtype.ext
      apply hA (fun l => (x l i).val) (fun l => (x l i).property) _ a b
      intro j
      simpa [← hx,read] using hw (e (i,j))
    let a : Fin k := ⟨0,by omega⟩
    let b : Fin k := ⟨1,by omega⟩
    exact (show a ≠ b by simp [a,b]) (hi (by rw [← hx,← hx,he a b]))
  have h : (univ.image S).card ≤ sfNumber k n := le_csSup (bounded k n) ⟨_,hf,rfl⟩
  simpa [card_image_of_injective _ inj,Fintype.card_fun,q] using h

theorem growth (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => (sfNumber k n : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 (thetaSF k)) := by
  have ht := theta_pos k
  apply tendsto_order.mpr
  constructor
  · intro r hr
    let b := max 0 r
    have hb : b < thetaSF k := max_lt ht hr
    have hb' : 0 ≤ b := le_max_left _ _
    obtain ⟨a,⟨m,hm,A,hA,ha⟩,hba⟩ := exists_lt_of_lt_csSup (by
      exact ⟨_,1,by decide,_,frac_code (frac_singleton k fun _ => true),rfl⟩) hb
    have ha₀ := hb'.trans_lt hba
    have hp : a^m = A.card := by rw [ha,rpow_inv_natCast_pow (by positivity) hm.ne']
    have hc : 0 < A.card := Nat.cast_pos.mp (hp ▸ pow_pos ha₀ m)
    have ha₁ : 1 ≤ a := ha.symm ▸ one_le_rpow (by exact_mod_cast hc) (by positivity)
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb' ha₀.le)
      ((div_lt_one ha₀).mpr hba)
    filter_upwards [eventually_gt_atTop 0, t.eventually (gt_mem_nhds
      (by positivity : 0 < 1/(A.card:ℝ)))] with n hn h
    apply lt_of_le_of_lt (le_max_right 0 r)
    apply lt_of_pow_lt_pow_left₀ n (by positivity)
    rw [rpow_inv_natCast_pow (by positivity) hn.ne']
    have hl := pow_le_pow_right₀ ha₁ (Nat.lt_mul_div_succ n hm).le
    rw [pow_mul,hp,pow_succ] at hl
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at h
    have h' := lt_of_mul_lt_mul_right (h.trans_le hl) (by positivity)
    exact h'.trans_le (by exact_mod_cast number_lower hk hA n)
  · intro b hb
    have h := (one_lt_div ht).mpr hb
    have t := (tendsto_pow_const_div_const_pow_of_one_lt 1 h).add
      (tendsto_pow_const_div_const_pow_of_one_lt 0 h)
    filter_upwards [eventually_gt_atTop 0,t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)+0<1))]
      with n hn hsmall
    apply lt_of_pow_lt_pow_left₀ n (ht.trans hb).le
    rw [rpow_inv_natCast_pow (by positivity) hn.ne']
    apply (number_upper hk hn).trans_lt
    simp only [pow_one,pow_zero,← add_div] at hsmall
    rwa [div_lt_one (by positivity),div_pow,lt_div_iff₀ (by positivity)] at hsmall

end Petals
end Shannon
