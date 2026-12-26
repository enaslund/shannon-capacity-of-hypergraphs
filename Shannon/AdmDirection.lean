module

public import Shannon.AdmForms

@[expose] public section

/-!
# Directional contacts for the signed price

By homogeneity the infimum of the positive secants at the centre is
the infimum of A(a,b,c) - a over positive a. Including a = 0 is harmless
by subadditivity and also makes the zero-weight cases elementary.
-/
noncomputable section
namespace Shannon.Adm
open Tensor Target
variable (V : Global adm)

def offsets (x : Fin 2 → ℝ) : Set ℝ :=
  {r | ∃ a, 0 ≤ a ∧ r = A V a (x 0) (x 1) - a}

def direction (x : Fin 2 → ℝ) := sInf (offsets V x)

lemma dir_le (x : Fin 2 → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    direction V x ≤ A V a (x 0) (x 1) - a := by
  refine csInf_le ?_ (show _ ∈ offsets V x from ⟨a,ha,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨z,_,rfl⟩
  exact sub_nonneg.mpr (signed.lower V ![z,x 0,x 1] 0)

lemma le_dir {r : ℝ} (x : Fin 2 → ℝ)
    (h : ∀ a, 0 ≤ a → r ≤ A V a (x 0) (x 1) - a) : r ≤ direction V x := by
  apply le_csInf (show (offsets V x).Nonempty from ⟨_,0,le_rfl,rfl⟩)
  rintro _ ⟨a,ha,rfl⟩
  exact h a ha

private lemma left_half (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b/2 ≤ A V a b c - a := by
  rcases hb.eq_or_lt with h|h
  · have h0 : a ≤ A V a b c := signed.lower V ![a,b,c] 0
    linarith
  have hS : S V b a ≤ A V a b c := by
    let f : Fin 2 → Fin 3 := ![1,0]
    rw [S,A,ordered.eq V ⟨0,h⟩,signed.eq V ⟨1,h⟩]
    refine V.transport _ _ ⟨f, ?_, ?_⟩
    · change ∀ i j k : Fin 2, Ak 2 (f i) (f j) (f k) → S2 i j k
      unfold f Ak S2
      decide
    · intro i
      fin_cases i <;> rfl
  linarith [(endpointLaws V).sun_estimate b a hb ha,
    mul_le_mul_of_nonneg_right (endpointLaws V).slope_lower hb]

private lemma inf_factor (x : Fin 2 → ℝ) {k r t : ℝ} (hk : 0 ≤ k)
    (h : ∀ a, 0 ≤ a → r ≤ k*(A V a (x 0) (x 1) - a) + t) :
    r ≤ k*direction V x + t := by
  rcases hk.eq_or_lt with he|hk'
  · simpa [← he] using h 0 le_rfl
  rw [← sub_le_iff_le_add,← div_le_iff₀' hk']
  exact le_dir V x (fun a ha => (div_le_iff₀' hk').mpr (sub_le_iff_le_add.mpr (h a ha)))

lemma direction_laws : ContactLaws (direction V) where
  lower x hx i := by
    apply le_dir
    intro a ha
    fin_cases i
    · exact left_half V _ _ _ ha (hx 0)
    · rw [A_swap]
      exact left_half V _ _ _ ha (hx 1)
  upper x hx := by
    have h := dir_le V x (a := 0) le_rfl
    have hb := signed.upper V (w := ![0,x 0,x 1]) (by
      intro i
      fin_cases i <;> simp [hx])
    rw [sub_zero] at h
    exact h.trans (by simpa [A,Fin.sum_univ_succ] using hb)
  mix w x y k l hx hy hk hl hw := by
    apply inf_factor V x hk
    intro a ha
    rw [add_comm]
    apply inf_factor V y hl
    intro b hb
    have h := dir_le V w (a := k*a+l*b) (by positivity)
    have h' : A V (k*a+l*b) (w 0) (w 1) ≤ k*A V a (x 0) (x 1)+l*A V b (y 0) (y 1) := by
      apply signed.mix V (by intro i; fin_cases i <;> simp [ha,hx])
        (by intro i; fin_cases i <;> simp [hb,hy]) hk hl
      intro i
      fin_cases i
      · exact le_rfl
      · exact hw 0
      · exact hw 1
    linarith only [h,h']

lemma dir_support (x : Fin 2 → ℝ) {p : Fin 2 → ℝ} (h : Contact (direction V) p x)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a + p 0 * b / x 0 + p 1 * c / x 1 ≤ A V a b c := by
  have hl := (h.support ![b,c] (by intro i; fin_cases i <;> simp [hb,hc])).trans
    (dir_le V _ ha)
  simp [Fin.sum_univ_succ] at hl
  linarith

end Shannon.Adm
