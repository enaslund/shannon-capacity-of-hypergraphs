module

public import Corners.Binary.Table
public import Corners.Beta

/-! # Completing the strict inequality at the even prime -/

public section
noncomputable section
namespace Corners.Binary
open Coding Finset

def label {m s : ℕ} (g : Cell → Fin m) (u : Fin s → Cell) (i : Fin s × Fin 2) :=
  bits (g (u i.1)) i.2

lemma rigid {s : ℕ} {u v w : Fin s → Cell} (hv : hist v = hist u) (hw : hist w = hist u)
    (hr : row ∘ u = row ∘ w) (hc : col ∘ u = col ∘ v)
    (he : label row v + label col v = label row w + label col w) :
    u = v ∧ u = w := by
  have h (i : Fin s) := cells (u i) (v i) (w i) (congrFun hr i) (congrFun hc i)
    (funext fun j => congrFun he (i,j))
  have hl (i : Fin s) (_ : i ∈ univ) : 2 * score (u i) ≤ score (v i) + score (w i) := by
    rcases h i with ⟨a,b⟩|k
    · rw [← a,← b,two_mul]
    · exact k.le
  have t := (sum_eq_sum_iff_of_le hl).mp (by
    rw [← mul_sum,sum_add_distrib,hist_sum hv,hist_sum hw,two_mul])
  have e (i : Fin s) := (h i).resolve_right (t i (mem_univ _)).not_lt
  exact ⟨funext fun i => (e i).1, funext fun i => (e i).2⟩

lemma encode_bound {n : ℕ} (hn : 0 < n) {u : Fin (311*n) → Cell}
    (hu : ∀ a, (hist u a).val = n * C a) :
    ((words u).card : ℝ) ≤ (theta 2 ^ (2*311))^n := by
  have : Nonempty (Fin (311*n)) := Fin.pos_iff_nonempty.mp (by positivity)
  obtain ⟨x,hx⟩ := project hu row rows (by decide) row_bound
  obtain ⟨y,hy⟩ := project hu col cols (by decide) col_bound
  have h := recycle (x := x) (y := y)
    (a := fun t => label row t.val) (b := fun t => label col t.val)
    (fun i j he => funext fun k => congrArg (fun z => bits z k.2)
      (congrArg Fin.val (congrFun (hx i j he) k.1)))
    (fun i j he => funext fun k => congrArg (fun z => bits z k.2)
      (congrArg Fin.val (congrFun (hy i j he) k.1))) (by
        intro i j k hr hc he
        obtain ⟨e,f⟩ := rigid ((same j).trans (same i).symm) ((same k).trans (same i).symm)
          (hx i k hr) (hy i j hc) he
        exact ⟨Subtype.ext e,Subtype.ext f⟩)
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    mul_comm (311*n),← mul_assoc,pow_mul] at h
  exact h

lemma growth_bound :
    (311:ℝ)^311 ≤ theta 2 ^ (2*311) * ↑(∏ a, C a^C a) := by
  have hp := theta_pos 2
  have hC : ∀ a, 0 < C a := by decide
  have hF : 0 < ∏ a, C a^C a := prod_pos fun a _ => pow_pos (hC _) _
  apply drop_polynomial (by positivity) 16 (C := 311^16)
  intro n hn
  obtain ⟨u,hu⟩ := realize total n
  have h := many total hn hu
  rw [Fintype.card_fin] at h
  have t := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at t
  apply le_trans t
  rw [mul_pow (theta 2 ^ (2*311)),← mul_assoc,← mul_pow]
  gcongr
  · linarith
  · exact encode_bound hn hu

lemma binary : (693:ℝ)/200 < theta 2 := by
  have ht := theta_pos 2
  have h : (693:ℝ)^(2*311) * ↑(∏ a, C a^C a) < (200^2*311:ℝ)^311 := by
    exact_mod_cast joint
  by_contra! e
  have f := pow_le_pow_left₀ ht.le e (2*311)
  have g := growth_bound.trans (mul_le_mul_of_nonneg_right f (by positivity))
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at g
  rw [mul_pow,← pow_mul,mul_comm (200^(2*311):ℝ)] at h
  exact h.not_ge g

theorem strict_two : beta < ratio 2 := by
  rw [ratio,lt_div_iff₀ (by positivity)]
  refine lt_trans ?_ binary
  have := beta_pos
  norm_num
  nlinarith [beta_sq]

end Corners.Binary
