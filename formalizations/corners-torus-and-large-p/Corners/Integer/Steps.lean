module

public import Corners.Regularity.Refine
public import Corners.Integer.Rate

/-! # The integer characterization of the corner-lifting constant -/

public section
noncomputable section
namespace Corners
open MeasureTheory Transfer Regularity

variable {d q : ℕ} {θ : Torus d} {A : Set (ℤ × ℤ)} {b δ : ℝ} {S : Block d}

private lemma small_step {x y h : Torus d} {u v r s j : ℤ}
    (hr : dist (r • θ) (u • θ + q • x) < δ/3)
    (hs : dist (s • θ) (v • θ + q • y) < δ/3)
    (ht : dist ((r+s+j) • θ) ((u+v) • θ + q • (x+y+h)) < δ/3)
    (hj : ‖j • θ‖ < δ) : ‖q • h‖ < 2*δ := by
  have e := (dist_sub_sub_le ((r+s+j) • θ) (r • θ + s • θ)
    ((u+v) • θ + q • (x+y+h)) (u • θ + q • x + (v • θ + q • y))).trans
    (add_le_add_right (dist_add_add_le _ _ _ _) _)
  have h₁ : (r+s+j) • θ - (r • θ + s • θ) = j • θ := by simp [add_smul]
  have h₂ : (u+v) • θ + q • (x+y+h) - (u • θ + q • x + (v • θ + q • y)) = q • h := by
    simp only [smul_add,add_smul]; abel
  rw [h₁,h₂,dist_eq_norm] at e
  linarith [norm_le_norm_add_norm_sub (j • θ) (q • h)]

lemma transferred_steps {T M : Type} {k : ℤ → T} {P : Test M ℤ} {J : Torus d → ℤ} {u v : ℤ}
    (hs : IntSteps θ δ A) (hc : Safe A k P)
    (hk : ∀ i j, k i = k j → ‖i • θ - j • θ‖ < δ/6)
    (he : ∀ x, ‖J x • θ - q • x‖ < δ/6)
    (hp : ∀ x y, (x,y) ∈ S → P.ok (u+J x) (v+J y) (u+v+J (x+y))) :
    Small q (2*δ) S := by
  have near (r a : ℤ) (x : Torus d) (h : k r = k (a+J x)) :
      dist (r • θ) (a • θ + q • x) < δ/3 := by
    apply (dist_triangle _ ((a+J x) • θ) _).trans_lt
    have h₁ := hk _ _ h
    rw [← dist_eq_norm] at h₁
    rw [add_smul,dist_add_left,dist_eq_norm (J x • θ)]
    rw [add_smul] at h₁
    linarith [he x]
  intro x y h h₁ h₂ h₃
  have hx := hp _ _ h₂
  have hy := hp _ _ h₃
  rw [add_right_comm x h y] at hx
  rw [← add_assoc x y h] at hy
  obtain ⟨r,s,j,ha,hb,hc,hr,ht,hu⟩ := hc _ _ _ _ _ _ (hp _ _ h₁) hx hy
  exact small_step (near r u x hr) (near s v y ht) (near _ (u+v) (x+y+h) hu)
    (hs r s j ha hb hc)

theorem integer_corner : IsGreatest (intRates @IntSteps) cLift := by
  have hl : 0 < cLift := (sum_exact.symm ▸ beta_pos : 0 < cSum).trans_le sum_le_lift
  refine ⟨Orbit.corner_rate,fun l h => rate_upper (P := @IntSteps) hl ?_ l h⟩
  intro n θ A b δ hn hδ hd hθ ha hb hs
  obtain ⟨s,k,hk⟩ := mesh (fun j : ℤ => j • θ) isCompact_univ (fun _ => Set.mem_univ _)
    (by positivity : 0 < δ/6)
  obtain ⟨B,P,hc,hp⟩ := refine_colors k ha hb
  obtain ⟨i,q,J,u,v,S,hq,_,he,hS,hv,h⟩ := transport hθ (by positivity : 0 < δ/6) hb P hp
  have ht := transferred_steps hs (hc i) hk he h
  obtain ⟨W,hw,hw',hm⟩ := ht.trim hq hS (by positivity) (by linarith)
  exact (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
    (hm.trans (volume_le_lift hn hw ⟨q,hq,hw'⟩))

end Corners
