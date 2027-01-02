module

public import Corners.Transfer.Lifts
public import Corners.Upper

/-! # From bounded integer lifts to measurable lifts on the torus -/

public section
noncomputable section
namespace Corners.Transfer
open Orbit Filter Topology MeasureTheory Finset
open scoped Classical

variable {d : ℕ} {b δ : ℝ} {θ : Torus d} {A : Set (ℤ × ℤ)}

lemma many_pairs (hb : 0 < b) (ha : HasDensity A b) :
    ∀ᶠ n in atTop, b/2 * area n ≤ ((window A n).card : ℝ) := by
  filter_upwards [ha.eventually (lt_mem_nhds (half_lt_self hb))] with n hn
  exact ((lt_div_iff₀ (area_pos n)).mp hn).le

lemma exact_sum {q : ℕ} {a b c : Torus d → Vec d} (ha : Lift q a) (hb : Lift q b)
    (hc : Lift q c) {x y : Torus d} (h : ∀ i, |a x i + b y i - c (x+y) i| < 1) :
    a x + b y = c (x+y) := by
  funext i
  apply sub_eq_zero.mp
  apply short_zero _ (h i)
  rw [AddCircle.coe_sub,AddCircle.coe_add,ha.2.2,hb.2.2,hc.2.2,Pi.add_apply,smul_add,sub_self]

lemma sum_converse (hθ : DenseRange (fun j : ℤ => j • θ)) (ha : HasDensity A b)
    (hb : 0 < b) (h : IntSums θ δ A) : b/512 ≤ beta^d := by
  obtain ⟨f,g,k,hf,hg,hk,he⟩ := h
  obtain ⟨F,a,h₁⟩ := lift_mesh hf
  obtain ⟨G,c,h₂⟩ := lift_mesh hg
  obtain ⟨K,e,h₃⟩ := lift_mesh hk
  let C (j : ℤ) := (a j,c j,e j)
  let P : Test (↥F × ↥G × ↥K) ℤ :=
    ⟨C,C,C,fun u v w => ∃ r s, (r,s) ∈ A ∧ u = C r ∧ v = C s ∧ w = C (r+s)⟩
  have hp : ∀ᶠ n in atTop, b/4 * area n ≤ ((passes P n).card:ℝ) := by
    filter_upwards [many_pairs hb ha] with n hn
    apply le_trans (b := b/2 * area n) (by gcongr; exact (area_pos _).le; linarith)
    refine hn.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,z.1,z.2,hz',rfl,rfl,rfl⟩
  obtain ⟨_,q,J,u,v,S,hq,hm,hJ,hS,hv,hs⟩ := transport hθ (by norm_num : (0:ℝ) < 1/10)
    hb (fun _ => P) hp
  have H₁ := shifted_lift hf hm hJ (hf.2 u)
  have H₂ := shifted_lift hg hm hJ (hg.2 v)
  have H₃ := shifted_lift hk hm hJ (u := u+v) (z := f u + g v)
    (by simp [hf.2,hg.2,add_smul])
  refine hv.trans ((best_spec (empty_common d).sums).mp (v_upper d) S hS
    ⟨q,_,_,_,hq,H₁,H₂,H₃,?_⟩)
  intro x y hxy
  obtain ⟨r,s,hrs,hr,ht,hu⟩ := hs x y hxy
  apply exact_sum H₁ H₂ H₃
  intro i
  have est {z : Vec d} (h : ‖z‖ < 1/10) : -(1/10:ℝ) < z i ∧ z i < 1/10 :=
    abs_lt.mp ((norm_le_pi_norm z i).trans_lt h)
  have hx := est (h₁ (u+J x) r (congrArg Prod.fst hr))
  have hy := est (h₂ (v+J y) s (congrArg (fun t => t.2.1) ht))
  have hz := est (h₃ (u+v+J (x+y)) (r+s) (congrArg (fun t => t.2.2) hu))
  have hsum := congrFun (he r s hrs) i
  simp only [shifted,Pi.add_apply,Pi.sub_apply] at hx hy hz hsum ⊢
  have t (w) := abs_lt.mp (error_bound hJ w i)
  rw [abs_lt]
  constructor <;> linarith [t x,t y,t (x+y)]

end Corners.Transfer
