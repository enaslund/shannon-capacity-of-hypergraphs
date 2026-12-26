module

public import Shannon.AdmFlow
public import Shannon.AdmContact

@[expose] public section

/-!
# Lower linear forms for the signed alphabet

An ordinary contact gives both a weight vector of price one and a linear
minorant. The square uses the contact in either role.
-/
noncomputable section
namespace Shannon.Adm

open Tensor Target

structure Tr (α : Type) where
  a : α
  b : α
  c : α

def Tr.swap {α : Type} (p : Tr α) : Tr α := ⟨p.a,p.c,p.b⟩

def Lower (V : Global adm) (p : Tr ℝ) : Prop :=
  ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
    p.a*x+p.b*y+p.c*z ≤ A V x y z

def Upper (V : Global adm) (p : Tr ℝ) : Prop :=
  0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ A V p.a p.b p.c ≤ 1

variable (V : Global adm)

lemma A_scale (a b c k : ℝ) (hk : 0 ≤ k) :
    A V (k*a) (k*b) (k*c) = k*A V a b c := by
  rw [A,A,← Target.signed.scale V _ hk]
  apply congrArg (Target.signed.price V)
  funext i
  fin_cases i <;> rfl

lemma price_laws : ContactLaws (Target.signed.price V) where
  lower _ hx i := (half_le_self (hx i)).trans (Target.signed.lower V _ _)
  upper _ := Target.signed.upper V
  mix _ _ _ _ _ hu hv ha hb h := Target.signed.mix V hu hv ha hb h

lemma ordinary {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hs : p + q + q = 1) :
    ∃ a b : ℝ, p ≤ a ∧ q ≤ b ∧ Upper V ⟨a,b,b⟩ ∧ Lower V ⟨p/a,q/b,q/b⟩ := by
  obtain ⟨w,hw⟩ := (price_laws V).exists_contact (p := ![p,q,q])
    (by intro i; fin_cases i <;> simp [hp.le,hq.le])
    (by simpa [Fin.sum_univ_succ,add_assoc] using hs)
  let a := w 0
  let b := w 1
  let c := w 2
  have ha : p ≤ a := hw.le 0
  have hb : q ≤ b := hw.le 1
  have hc : q ≤ c := hw.le 2
  have ha' := hp.trans_le ha
  have hb' := hq.trans_le hb
  have hc' := hq.trans_le hc
  have hw' : A V a b c = 1 := by
    have he : ![a,b,c] = w := by funext i; fin_cases i <;> rfl
    rw [A, he, hw.unit]
  have hl (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
      p/a*x + q/b*y + q/c*z ≤ A V x y z := by
    have h := hw.support ![x,y,z] (by intro i; fin_cases i <;> simp [hx.le,hy.le,hz.le])
    simp [Fin.sum_univ_succ] at h
    change p*x/a + (q*y/b + q*z/c) ≤ A V x y z at h
    simpa only [div_mul_eq_mul_div,add_assoc] using h
  have he : b = c := by
    have h := hl a c b ha' hc' hb'
    rw [A_swap V a c b,hw'] at h
    rw [div_mul_cancel₀ _ ha'.ne'] at h
    field_simp at h
    have hsq : q*(b-c)^2 ≤ 0 := by
      linarith only [h,congrArg (fun t => t*b*c) hs]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hsq hq) (sq_nonneg _)))
  rw [← he] at hw' hl
  exact ⟨a,b,ha,hb,⟨ha',hb',hb',hw'.le⟩,hl⟩

lemma upper_unit {u : ℝ} (hu : 0 < u) (h : capacity (Ak 2) ≤ u) :
    Upper V ⟨u⁻¹,u⁻¹,u⁻¹⟩ := by
  refine ⟨inv_pos.mpr hu,inv_pos.mpr hu,inv_pos.mpr hu,?_⟩
  have he := A_scale V 1 1 1 u⁻¹ (inv_nonneg.mpr hu.le)
  simp only [mul_one,exact_unit] at he
  exact he.trans_le ((inv_mul_le_iff₀ hu).mpr (by simpa))

lemma lower_unit : Lower V ⟨1,lam V,0⟩ := by
  intro x y z hx hy hz
  let f : Fin 2 → Fin 3 := ![1,0]
  have h : S V y x ≤ A V x y z := by
    rw [S,A,ordered.eq V ⟨0,hy⟩,Target.signed.eq V ⟨1,hy⟩]
    refine V.transport _ _ ⟨f, ?_, ?_⟩
    · change ∀ i j k : Fin 2, Ak 2 (f i) (f j) (f k) → S2 i j k
      unfold f Ak S2
      decide
    · intro i
      fin_cases i <;> rfl
  simpa only [one_mul,zero_mul,add_zero] using
    ((endpointLaws V).sun_estimate y x hy.le hx.le).trans h

lemma lower_end : Lower V ⟨1/(2*lam V),1/2,1/2⟩ := by
  intro x y z hx hy hz
  have h := ((endpointLaws V).signed_estimate x ((y+z)/2) hx.le (by positivity)).trans
    ((endpointLaws V).average x y z hx.le hy.le hz.le)
  simp only [one_div,lam]
  rw [div_eq_mul_inv] at h
  linarith

lemma lower_swap {p : Tr ℝ} (hp : Lower V p) : Lower V p.swap := by
  intro x y z hx hy hz
  rw [A_swap V x y z]
  simp only [Tr.swap]
  linarith only [hp x z y hx hz hy]

set_option maxHeartbeats 600000 in
lemma square_core {p m k s : Tr ℝ} (hp : Lower V p) (hm : Lower V m) (hk : Upper V k)
    (h₁ : 0 ≤ p.b) (h₂ : 0 ≤ p.c)
    (hS : ∀ {x y}, 0 < x → 0 < y → s.b*x + s.a*y ≤ S V x y) :
    Lower V ⟨p.a*k.a + p.b*m.a*k.b + p.c*s.a*k.c,
      p.b*m.b*k.b + p.c*s.a*k.a, p.b*(m.a*k.a+m.c*k.c) + p.c*s.b*k.b⟩ := by
  intro x y z hx hy hz
  obtain ⟨ha,hb,hc,hu⟩ := hk
  have hy' := div_pos hy hx
  have hz' := div_pos hz hx
  have hs := square V _ _ _ _ _ hy' hz' ha hb hc
  have he := hm (k.b+z/x*k.a) (y/x*k.b) (z/x*k.c)
    (by positivity) (by positivity) (by positivity)
  have hf := (endpointLaws V).sun_estimate (z/x*k.b) (k.c+y/x*k.a)
    (by positivity) (by positivity)
  have hl := lam_pos V
  have hf' := hS (x := z/x*k.b) (y := k.c+y/x*k.a) (by positivity) (by positivity)
  have hq : 0 < A V (k.b+z/x*k.a) (y/x*k.b) (z/x*k.c) :=
    lt_of_lt_of_le (show 0 < k.b + z/x*k.a by positivity)
      (Target.signed.lower V ![k.b+z/x*k.a,y/x*k.b,z/x*k.c] 0)
  have hr : 0 < S V (z/x*k.b) (k.c+y/x*k.a) := by
    change _ + lam V * _ ≤ _ at hf
    exact lt_of_lt_of_le (by positivity) hf
  have ho := (hp _ _ _ ha hq hr).trans (hs.trans
    (mul_le_of_le_one_right (Target.signed.nonneg V _) hu))
  have fact := A_scale V 1 (y/x) (z/x) x hx.le
  rw [mul_one,mul_div_cancel₀ _ hx.ne',mul_div_cancel₀ _ hx.ne'] at fact
  have hh := (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left he h₁))
    (mul_le_mul_of_nonneg_left hf' h₂)).trans ho
  rw [fact]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh hx.le)
  field_simp
  exact le_of_eq (by ring)

lemma square_form {p m k : Tr ℝ} (hp : Lower V p) (hm : Lower V m) (hk : Upper V k)
    (h₁ : 0 ≤ p.b) (h₂ : 0 ≤ p.c) :
    Lower V ⟨p.a*k.a + p.b*m.a*k.b + p.c*k.c,
      p.b*m.b*k.b + p.c*k.a, p.b*(m.a*k.a+m.c*k.c) + p.c*lam V*k.b⟩ := by
  have hS {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      lam V*x + 1*y ≤ S V x y := by
    simpa [lam,add_comm] using (endpointLaws V).sun_estimate x y hx.le hy.le
  simpa only [mul_one] using square_core V (s := ⟨1,lam V,0⟩) hp hm hk h₁ h₂ hS

end Shannon.Adm
