module

public import Shannon.Contacts

@[expose] public section

/-!
# Contacts on a ternary line with one exceptional weight

We use the total mass of the equal pair as the first coordinate. In these
coordinates the upper and lower bounds needed for the contact theorem
follow from the two independent letters and the singleton.
-/

noncomputable section
namespace Shannon.Axial
open Tensor Target

variable {T : Graph}

structure TritContact (V : Global T) where
  p : ℝ
  a : ℝ
  b : ℝ
  p_pos : 0 < p
  p_lt : p < 1
  pa : 1-p ≤ 2*a
  pb : p ≤ b
  a_le : 2*a ≤ 1
  b_le : b ≤ 1
  unit : K V a a b = 1
  line : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → (1-p)/a*x + p/b*y ≤ K V x x y

namespace TritContact
variable {V : Global T} (t : TritContact V)

lemma ap : 0 < t.a := by linarith [t.p_lt,t.pa]
lemma bp : 0 < t.b := t.p_pos.trans_le t.pb

/-- The exceptional letter has unit weight in a mask product. -/
def ordinary := t.a / t.b

lemma ordinary_pos : 0 < t.ordinary := div_pos t.ap t.bp

lemma bill : K V t.ordinary t.ordinary 1 = 1/t.b := by
  have h := ternary.scale V ![t.a,t.a,t.b] (inv_nonneg.mpr t.bp.le)
  rw [show ternary.price V ![t.a,t.a,t.b] = 1 from t.unit,mul_one] at h
  rw [K,one_div,← h]
  congr 1
  funext i
  fin_cases i <;> simp [ordinary,div_eq_mul_inv,mul_comm,t.bp.ne']

private def paired (V : Global T) (x : Fin 2 → ℝ) :=
  K V (x 0/2) (x 0/2) (x 1)

private theorem laws (V : Global T) : ContactLaws (paired V) where
  lower x hx i := by
    fin_cases i
    · exact ternary.lower V ![x 0/2,x 0/2,x 1] 0
    · exact (half_le_self (hx 1)).trans (ternary.lower V ![x 0/2,x 0/2,x 1] 2)
  upper x hx := by
    rw [Fin.sum_univ_two]
    have e := div_nonneg (hx 0) (by norm_num : (0:ℝ) ≤ 2)
    exact (K_upper V _ _ _ e e (hx 1)).trans_eq (by ring)
  mix w u v α β hu hv hα hβ h := by
    apply ternary.mix V _ _ hα hβ
    · intro i
      fin_cases i <;> simp <;> linarith [h 0,h 1]
    · intro i
      fin_cases i <;> simp [hu,div_nonneg]
    · intro i
      fin_cases i <;> simp [hv,div_nonneg]

theorem exists_at (V : Global T) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    ∃ t : TritContact V, t.p = p := by
  have hq := sub_pos.mpr hp'
  obtain ⟨w,h⟩ := (laws V).exists_contact (p := ![1-p,p])
    (by intro i; fin_cases i <;> simp [hp.le,hq.le]) (by simp [Fin.sum_univ_two])
  have hw : K V (w 0/2) (w 0/2) (w 1) = 1 := h.unit
  have h0 : 0 < w 0 := hq.trans_le (h.le 0)
  have h1 : 0 < w 1 := hp.trans_le (h.le 1)
  have e0 : 1-p ≤ 2*(w 0/2) := (h.le 0).trans_eq (by ring)
  refine ⟨⟨p,w 0/2,w 1,hp,hp',e0,h.le 1,(K_lower V _ _ (by positivity)).trans_eq hw,
    (ternary.lower V ![w 0/2,w 0/2,w 1] 2).trans_eq hw,hw,?_⟩,rfl⟩
  intro x y hx hy
  have e := h.support ![2*x,y] (by intro i; fin_cases i <;> simp [hx,hy])
  simp [Fin.sum_univ_two,paired] at e
  refine le_trans (le_of_eq ?_) e
  field_simp

end TritContact
end Shannon.Axial
