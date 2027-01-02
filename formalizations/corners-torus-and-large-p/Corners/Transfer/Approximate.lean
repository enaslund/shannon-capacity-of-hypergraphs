module

public import Corners.Transfer.Transport

/-! # Controlling a finite cyclic group and a weakly uniform projection together -/

@[expose] public section
noncomputable section
namespace Corners.Transfer
open Finset MeasureTheory Filter Topology

variable {A : Type} [Fintype A] {d : ℕ} {ρ b ε : ℝ}
    {m : ℕ → ℕ} [∀ n, NeZero (m n)] {π : ∀ n, ZMod (m n) →+ Torus d}

def UniformLimit {m : ℕ → ℕ} [∀ n, NeZero (m n)]
    (π : ∀ n, ZMod (m n) →+ Torus d) : Prop :=
  ∀ f : Torus d → ℝ, Continuous f →
    Tendsto (fun n => (∑ x, f (π n x)) / (m n:ℝ)) atTop (𝓝 (∫ x, f x))

lemma near (hp : UniformLimit π) (θ : Torus d) (hρ : 0 < ρ) :
    ∃ (n : ℕ) (a : ZMod (m n)), ‖π n a - θ‖ < ρ := by
  let f (x : Torus d) := max (ρ - ‖x-θ‖) 0
  have hc : Continuous f := by unfold f; fun_prop
  have h : 0 < ∫ x, f x := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun x => le_max_right _ _)
    (x := θ) (by simp [f,max_eq_left hρ.le,hρ.ne'])
  obtain ⟨n,hn⟩ := ((hp f hc).eventually (lt_mem_nhds h)).exists
  by_contra! he
  have hz (x) : f (π n x) = 0 := max_eq_right (sub_nonpos.mpr (he n x))
  simp [hz] at hn

/-- Choose an element approximating a generic rotation to accuracy
ρ/(i+1). The phase tracking lemma uses multiples of size at most i. -/
lemma approximate (hπ : UniformLimit π) (hρ : 0 < ρ) (hε : 0 < ε)
    (P : ∀ n, Test A (ZMod (m n))) (h : ∀ n, b ≤ score (P n) 0) :
    ∃ (n q : ℕ) (J : Torus d → ℤ) (u v : ZMod (m n)) (S : Block d),
      0 < q ∧ Measurable J ∧ (∀ x, ‖π n (J x) - q • x‖ < ρ) ∧
      MeasurableSet S ∧ b-ε ≤ volume.real S ∧
      ∀ x y, (x,y) ∈ S → (P n).ok (u+J x) (v+J y) (u+v+J (x+y)) := by
  have : Nonempty A := ⟨(P 0).left 0⟩
  obtain ⟨ω,_,hθ⟩ := Orbit.realization (d := d) MeasurableSet.univ one_pos
  let θ := 1 • ω.2.2
  obtain ⟨N,r,hr,hc⟩ := controls A hε
  choose n a ha using fun i : ℕ => near hπ θ (by positivity : 0 < ρ/2/(i+1:ℝ))
  choose z hz using fun j => hc (P j)
  let k (i : ℕ) := ((a i).val : ℤ)
  obtain ⟨i,_,q,J,hq,hm,hj,he,hd⟩ := track hθ (lt_min (half_pos hρ) hr)
    (fun i t => k i • z (n i) t) 0
  let F (x : Torus d) := J x * k i
  have hF : Measurable F := hm.mul measurable_const
  have hc (x y) : b-ε ≤ score (P (n i)) ↑(F x + F y - F (x+y)) := by
    have h' := hz (n i) (F x + F y - F (x+y)) (fun t => by
      rw [show F x + F y - F (x+y) = (J x+J y-J (x+y))*k i by unfold F; ring,mul_smul]
      exact (hd x y t).trans_le (min_le_right _ _))
    exact sub_le_iff_le_add.mpr ((h _).trans h')
  obtain ⟨u,v,S,hS,hb,ht⟩ := cyclic_translate (P (n i)) hF hc
  refine ⟨n i,q,F,u,v,S,hq,hF,?_,hS,hb,ht⟩
  intro x
  have hcast : (F x : ZMod (m (n i))) = J x • a i := by simp [F,k,zsmul_eq_mul]
  rw [hcast,map_zsmul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (J x • θ) _).trans_lt
  have hj' : ‖J x‖ ≤ (i:ℝ) + 1 := by
    rw [Int.norm_eq_abs]
    apply le_trans (b := (i:ℝ)) _ (by linarith)
    exact abs_le.mpr (by exact_mod_cast hj x)
  have hl : ‖J x • π (n i) (a i) - J x • θ‖ ≤ ρ/2 := by
    rw [← smul_sub]
    exact (norm_zsmul_le _ _).trans ((mul_le_mul_of_nonneg_right hj' (norm_nonneg _)).trans
      (le_div_iff₀' (by positivity) |>.mp (ha i).le))
  have hu : ‖J x • θ - q • x‖ < ρ/2 := (he x).trans_le (min_le_left _ _)
  linarith

end Corners.Transfer
