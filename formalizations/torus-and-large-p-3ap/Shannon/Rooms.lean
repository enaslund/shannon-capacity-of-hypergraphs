module

public import Shannon.Stream

@[expose] public section

/-! # Prices that persist for nearby inputs -/

namespace Shannon.Row
noncomputable section
open Set MeasureTheory Filter Topology Shannon.Tree

variable {F H : Family} {x y : ℝ} {X : Tree}
  {ι : Type} {l : Filter ι}

/-- A membership which also holds for nearby letters and inputs. -/
def room (F : Family) (x : ℝ) := Prod.mk x ⁻¹' interior {p : ℝ × Tree | p.2 ∈ F p.1}

lemma room_open (F : Family) (x : ℝ) : IsOpen (room F x) :=
  isOpen_interior.preimage (continuous_const.prodMk continuous_id)

lemma room_sub (F : Family) (x : ℝ) : room F x ⊆ F x := fun X h =>
  interior_subset (s := {p : ℝ × Tree | p.2 ∈ F p.1}) (a := (x,X)) h

lemma room_near (h : X ∈ room F x) {f : ι → ℝ} {g : ι → Tree}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 X)) :
    ∀ᶠ i in l, g i ∈ F (f i) :=
  (hf.prodMk_nhds hg).eventually (mem_interior_iff_mem_nhds.mp h)

lemma room_of_lt (hm : Monotone F) (h : x < y) : interior (F x) ⊆ room F y := by
  intro Z hz
  exact mem_interior_iff_mem_nhds.mpr
    (show ∀ᶠ w : ℝ × Tree in 𝓝 (y,Z), w.2 ∈ F w.1 from by
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds h),
        continuousAt_snd.eventually (isOpen_interior.eventually_mem hz)] with w h₁ h₂
      exact hm (LT.lt.le h₁) (interior_subset h₂))

lemma room_mono (hm : Monotone F) : Monotone (room F) := by
  intro x y h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact (interior_maximal (room_sub F _) (room_open F _)).trans (room_of_lt hm h)

lemma safe_room (hf : Safe F) : Safe (room F) :=
  fun _ _ _ _ _ _ a b c => hf (room_sub F _ a) (room_sub F _ b) (room_sub F _ c)

section
variable [regime : Policy] (V : Prices)

def cash (F : Family) (x : ℝ) := budget.gain V (room F x)

lemma cash_bound (F : Family) (x) : cash V F x ∈ Icc (0:ℝ) 1 :=
  budget.bounds V (room_open F x)

lemma cash_mono (hm : Monotone F) : Monotone (cash V F) :=
  fun x y h => budget.mono V (room_open F x) (room_open F y) (room_mono hm h)

lemma before (hm : Monotone F) (h : x < y) :
    quote V (F x) ≤ cash V F y :=
  budget.mono V isOpen_interior (room_open F y) (room_of_lt hm h)

end

def times (a : ℤ) (s : Tree) (E : Set Tree) := (fun Z => a • Z+s) ⁻¹' E
lemma times_open {E : Set Tree} (h : IsOpen E) (a s) : IsOpen (times a s E) :=
  h.preimage (by fun_prop)

section
variable [regime : Policy] (V : Prices)

lemma times_gain {E : Set Tree} (he : IsOpen E) {a : ℤ} {n : ℕ} (h : |a| = 2^n) (t : Tree) :
    budget.gain V E ≤ budget.gain V (times a t E) := budget.affine V h t he

lemma rectangle {E : Set Fork} {A B : Set Tree} {a b : ℝ}
    (he : IsOpen E) (ha : IsOpen A) (hb : IsOpen B)
    (h : ∀ X ∈ A, ∀ Y ∈ B, (X,Y) ∈ E) (hn : 0 ≤ a)
    (hu : a ≤ budget.gain V A) (hv : b ≤ budget.gain V B) :
    a*b ≤ pair.gain V E := by
  apply (mul_le_mul_of_nonneg_left hv hn).trans
  apply (mul_le_mul_of_nonneg_right hu (budget.bounds V hb).1).trans
  rw [← Budget.prod _ _ _ ha hb]
  exact pair.mono V (ha.prod hb) he fun p hp => h _ hp.1 _ hp.2

end

namespace Law
variable (p : Law)

@[fun_prop] lemma continuous_b : Continuous p.b := by unfold b; fun_prop
@[fun_prop] lemma continuous_A : Continuous p.A := by unfold A; fun_prop
@[fun_prop] lemma continuous_L : Continuous p.L := by unfold L; fun_prop

@[fun_prop] lemma continuous_move : Continuous (fun x : ℝ × Tree => p.move x.1 x.2) := by
  unfold move; fun_prop

lemma near_move {f : ι → ℝ} {g : ι → Tree}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 X)) :
    Tendsto (fun i => p.move (f i) (g i)) l (𝓝 (p.move x X)) :=
  (p.continuous_move.tendsto _).comp (hf.prodMk_nhds hg)

lemma b_near {f : ι → ℝ} (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => p.b (f i)) l (𝓝 (p.b x)) :=
  (p.continuous_b.tendsto _).comp hf

end Law
end
end Shannon.Row
