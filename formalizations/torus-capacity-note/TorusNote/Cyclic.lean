module

public import TorusNote.Removal
public import TorusNote.Rotation

@[expose] public section

/-!
## Cyclic models of symmetric windows

Embed [-i,i] in a larger odd cyclic group. The modulus exceeds 4i, so
no false progressions are introduced. Rounding the coordinates of θ to
the grid costs less than r over the entire window, with fixed padding C.
-/

noncomputable section
namespace TorusNote
open Model Shannon Finset Filter
open scoped Topology BigOperators Classical

def cyclic (C : ℕ) : Model where
  size i := 2*C*(2*i+1)+1
  positive _ := Nat.succ_pos _
  odd i := ⟨C*(2*i+1),by ring⟩

variable {C i n : ℕ} {r : ℝ} {A : Set ℤ}

lemma cyclic_size (C i : ℕ) : (cyclic C).size i = 2*C*(2*i+1)+1 := rfl

lemma cyclic_lower (hC : 0 < C) (i : ℕ) : 4*i < (cyclic C).size i := by
  rw [cyclic_size]
  nlinarith

lemma cyclic_upper (C i : ℕ) : (cyclic C).size i ≤ (2*C+1)*(2*i+1) := by
  rw [cyclic_size]
  nlinarith

lemma cyclic_growth (hC : 0 < C) :
    Tendsto (fun i => ((cyclic C).size i:ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro i
  exact_mod_cast (show i ≤ (cyclic C).size i by have := cyclic_lower hC i; omega)

lemma no_wrap (hC : 0 < C) {x : ℤ} (hx : -(4*(i:ℤ)) ≤ x ∧ x ≤ 4*i)
    (he : (x : (cyclic C).G i) = 0) : x = 0 := by
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd x _).mp he
  have hi := cyclic_lower hC i
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)

def imageWindow (C : ℕ) (A : Set ℤ) (i : ℕ) : Finset ((cyclic C).G i) :=
  (window A i).image Int.cast

lemma imageWindow_card (hC : 0 < C) (A : Set ℤ) (i : ℕ) :
    (imageWindow C A i).card = (window A i).card := by
  apply card_image_of_injOn
  intro x hx y hy he
  have h₁ := (mem_window.mp hx).1
  have h₂ := (mem_window.mp hy).1
  apply sub_eq_zero.mp
  exact no_wrap hC (i := i) (by omega) (by rw [Int.cast_sub]; exact sub_eq_zero.mpr he)

def signal (C : ℕ) (A : Set ℤ) : (cyclic C).Signal :=
  fun i x => if x ∈ imageWindow C A i then 1 else 0

lemma signal_values (C : ℕ) (A : Set ℤ) : UnitRange (signal C A) := by
  intro i x
  unfold signal
  split <;> simp

lemma signal_mean (hC : 0 < C) (A : Set ℤ) (i : ℕ) :
    (𝔼 x, signal C A i x) = ((window A i).card:ℝ)/(cyclic C).size i := by
  unfold signal
  rw [Fintype.expect_eq_sum_div_card,sum_boole,ZMod.card]
  simp [imageWindow_card hC]

lemma signal_preimage {x : (cyclic C).G i} (hx : 0 < signal C A i x) :
    ∃ j ∈ window A i, (j : (cyclic C).G i) = x := by
  by_cases h : x ∈ imageWindow C A i
  · exact mem_image.mp h
  simp [signal,h] at hx

def rounded (C : ℕ) (t : UnitAddCircle) : (cyclic C).Freq :=
  fun i => ZMod.toAddCircle.comp (AddMonoidHom.mulRight
    (⌊(((cyclic C).size i:ℝ) * frac t)⌋ : (cyclic C).G i))

lemma rounded_one (C i : ℕ) (t : UnitAddCircle) :
    ‖rounded C t i 1 - t‖ ≤ 1/((cyclic C).size i:ℝ) := by
  let m := (cyclic C).size i
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr ((cyclic C).positive i)
  change ‖ZMod.toAddCircle ((1:ZMod m) * (⌊(m:ℝ)*frac t⌋ : ZMod m)) - t‖ ≤ _
  rw [one_mul,ZMod.toAddCircle_intCast]
  have hh := norm_coe_le ((⌊(m:ℝ)*frac t⌋:ℝ)/m - frac t)
  rw [AddCircle.coe_sub,coe_frac] at hh
  apply hh.trans
  rw [div_sub' hm.ne',abs_div,abs_of_pos hm]
  apply div_le_div_of_nonneg_right _ hm.le
  rw [abs_le]
  constructor <;> linarith [Int.lt_floor_add_one ((m:ℝ)*frac t),Int.floor_le ((m:ℝ)*frac t)]

lemma map_int {m : ℕ} (χ : ZMod m →+ UnitAddCircle) (j : ℤ) :
    χ j = j • χ 1 := by rw [← map_zsmul,zsmul_eq_mul,mul_one]

lemma rounded_limit (hC : 0 < C) (t : UnitAddCircle) :
    Tendsto (fun i => rounded C t i 1) (along : Filter ℕ) (𝓝 t) := by
  apply Tendsto.mono_left _ along_le
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (cyclic_growth hC))
    (fun i => norm_nonneg _) (fun i => rounded_one C i t)

lemma rounded_window (hC : 1 < C*r) (hr : 0 < r) (t : UnitAddCircle) {j : ℤ}
    (hj : -(i:ℤ) ≤ j ∧ j ≤ i) : ‖rounded C t i j - j • t‖ < r := by
  have hi : ‖j‖ ≤ (i:ℝ) := by
    rw [Int.norm_eq_abs]
    exact_mod_cast (abs_le.mpr hj)
  have hm : 0 < ((cyclic C).size i:ℝ) := Nat.cast_pos.mpr ((cyclic C).positive i)
  have he : (i:ℝ) * C ≤ (cyclic C).size i := by
    exact_mod_cast (show i*C ≤ (cyclic C).size i by rw [cyclic_size]; nlinarith)
  rw [map_int,← smul_sub]
  apply (norm_zsmul_le _ _).trans_lt
  apply (mul_le_mul hi (rounded_one C i t) (norm_nonneg _) (by positivity)).trans_lt
  rw [← mul_div_assoc,mul_one,div_lt_iff₀ hm]
  by_cases hi0 : i = 0
  · subst i; rw [Nat.cast_zero]
    exact mul_pos hr hm
  nlinarith [mul_lt_mul_of_pos_left hC (by positivity : 0 < (i:ℝ)),
    mul_le_mul_of_nonneg_right he hr.le]

lemma transfer_norm {G : Type} [SeminormedAddCommGroup G] {a b c d : G} {δ r : ℝ}
    (ha : ‖a-c‖ < r) (hb : ‖b-d‖ < r) (h : ‖c-d‖ < δ) : ‖a-b‖ < δ+2*r := by
  simp only [← dist_eq_norm] at ha hb h ⊢
  linarith [dist_triangle a c b, dist_triangle_right c b d]

variable {θ : Torus n} {δ : ℝ}

lemma signal_steps (hC : 0 < C) (hCr : 1 < C*r) (hr : 0 < r)
    (hs : StepBound A θ δ) {x y z : (cyclic C).G i}
    (hx : 0 < signal C A i x) (hy : 0 < signal C A i y) (hz : 0 < signal C A i z)
    (he : x+z = y+y) (j : Fin n) :
    ‖rounded C (θ j) i x - rounded C (θ j) i y‖ < δ+2*r := by
  obtain ⟨a,ha,rfl⟩ := signal_preimage hx
  obtain ⟨b,hb,rfl⟩ := signal_preimage hy
  obtain ⟨c,hc,rfl⟩ := signal_preimage hz
  obtain ⟨ha,ha'⟩ := mem_window.mp ha
  obtain ⟨hb,hb'⟩ := mem_window.mp hb
  obtain ⟨hc,hc'⟩ := mem_window.mp hc
  have e : a+c = b+b := sub_eq_zero.mp (no_wrap hC (i := i) (by omega)
    (by rw [Int.cast_sub,Int.cast_add,Int.cast_add,he,sub_self]))
  have h := hs b (a-b) (by rwa [show b-(a-b) = c by omega]) hb' (by simpa)
  apply transfer_norm (rounded_window hCr hr _ ha) (rounded_window hCr hr _ hb)
  rw [← sub_smul]
  exact (norm_le_pi_norm ((a-b) • θ) j).trans_lt h

def distinguished (C : ℕ) (θ : Torus n) : Finset (cyclic C).Freq :=
  univ.image (fun j => rounded C (θ j))

lemma core_steps (hC : 0 < C) (hCr : 1 < C*r) (hr : 0 < r)
    (hs : StepBound A θ δ) {ζ ρ : ℝ} {s : Finset (cyclic C).Freq}
    {V : Finset ((cyclic C).G i)}
    (hV : Core (signal C A) (distinguished C θ) r ζ s ρ i V)
    {x y z} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) (h : Near s ρ (2*y-x-z))
    (j : Fin n) : ‖rounded C (θ j) i x - rounded C (θ j) i y‖ < δ+4*r := by
  obtain ⟨a,b,ha,hb,h₁,h₂,h₃⟩ := hV.realize x hx y hy z hz h
  have ht := signal_steps hC hCr hr hs h₁ h₂ h₃ (by ring) j
  have hm : rounded C (θ j) ∈ distinguished C θ := mem_image.mpr ⟨j,mem_univ _,rfl⟩
  rw [show δ+4*r = δ+2*r+2*r by ring]
  refine transfer_norm ?_ ?_ ht
  · simpa only [map_add,sub_add_cancel_left,norm_neg] using ha _ hm
  · simpa only [map_add,sub_add_cancel_left,norm_neg] using hb _ hm

end TorusNote
