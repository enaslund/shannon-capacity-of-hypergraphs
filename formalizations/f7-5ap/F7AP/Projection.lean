module

public import F7AP.Zero

/-!
# Capacity from the two linear labels

First require the pᵢ to be constant. The vᵢ, yᵢ and sᵢ can then be
treated together as a second linear label. The address score finishes
the proof after both projections.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five.Zero

variable {k : ℕ}

def model (k : ℕ) := (space ((Fin k → B) × Extra)).pull output

def first (z : Letter k) (i : Fin k) := (labels z i).1
def second (z : Letter k) (i : Fin k) := (labels z i).2

def stage (k : ℕ) : Model (Letter k) where
  edge t := (model k).edge t ∧ Same (fun i => first (t i))
  diag z := ⟨(model k).diag z, fun _ => rfl⟩

def finalStage (k : ℕ) : Model (Letter k) where
  edge t := (stage k).edge t ∧ Same (fun i => second (t i))
  diag z := ⟨(stage k).diag z, fun _ => rfl⟩

theorem first_ap (t : Row (Letter k)) (h : (model k).edge t) :
    AP (fun i => first (t i)) := by
  have ht : AP (fun i => output (t i)) := h
  apply AP.pi
  intro j
  have eq (z : Letter k) : first z j = (block z j).1 - (extra z).1 := by
    simp [first, block, extra]
  simp only [eq]
  exact (ht.fst.eval j).fst.sub ht.snd.fst

theorem second_ap (t : Row (Letter k)) (h : (stage k).edge t) :
    AP (fun i => second (t i)) := by
  have ht : AP (fun i => output (t i)) := h.1
  apply AP.pi
  intro j
  have hj : AP (fun i => block (t i) j) := ht.fst.eval j
  have he : AP (fun i => extra (t i)) := ht.snd
  have diff (z : Letter k) : (block z j).1 - (extra z).1 = first z j := by
    simp [first, block, extra]
  have addr (z : Letter k) :
      g (extra z).1 (extra z).2 - g (block z j).1 (block z j).2.2.1 = (second z j).2.1 := by
    simp only [extra, block, g_solve, sub_sub_cancel, second]
  have hf : Same (fun i => (block (t i) j).1 - (extra (t i)).1) :=
    fun i => (diff _).trans ((congrFun (h.2 i) j).trans (diff _).symm)
  have hy := Address.difference he.fst he.snd hj.snd.snd.fst hf
  simp only [addr] at hy
  exact hj.snd.fst.pair (hy.pair hj.snd.snd.snd)

theorem discrete (k : ℕ) : Fintype.card (Letter k) ≤ (finalStage k).val := by
  let D := Model.discrete (Letter k)
  refine (D.discrete_le (fun _ h => h)).trans
    ((finalStage k).score D (fun z => Address.price (address z)) ?_)
  intro t h
  have ht : AP (fun i => output (t i)) := h.1.1
  have he : AP (fun i => (base (t i), solve (base (t i)) (address (t i)))) := ht.snd
  have hs := Address.scored he.fst he.snd (by
    intro i
    rw [g_solve]
    exact (t i).1.1.property)
  simp only [g_solve] at hs
  apply hs.imp
  intro ⟨hb, ha⟩ i
  exact equal (ha i) (funext fun j =>
    Prod.ext (congrFun (h.1.2 i) j) (congrFun (h.2 i) j)) (hb i)

private theorem projection {E : Type} [AddCommGroup E] [Module K E] [Fintype E]
    [Module.Free K E] [Module.Finite K E] {m : ℕ} (hm : 0 < m)
    (dim : Module.finrank K E = m) (card : Fintype.card E = 7^m)
    {X Y : Model (Letter k)} (π : Letter k → E)
    (h : ∀ t, X.edge t → AP (fun i => π (t i)))
    (f : ∀ t, X.edge t → Same (fun i => π (t i)) → Y.edge t) :
    x^m * Y.val ≤ 7^m * X.val := by
  simpa only [space_val _ dim hm, card, Nat.cast_pow, Nat.cast_ofNat] using X.project Y π h f

def mass (k : ℕ) : ℝ := 23040 * (1 - (16636 / 16807 : ℝ)^k)

theorem count_real (k : ℕ) :
    (Fintype.card (Letter k) : ℝ) = 7^(10*k) * mass k := by
  have h : (7^5 * 16636 : ℕ)^k ≤ (7^10)^k := Nat.pow_le_pow_left (by decide) _
  rw [count, Nat.cast_mul, Nat.cast_sub h]
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (7^5 * 16636 : ℝ) = 7^10 * (16636 / 16807) by norm_num,
    mul_pow (7^10 : ℝ), pow_mul]
  unfold mass
  ring

theorem lower (hk : 0 < k) : x^(10*k) * mass k ≤ (model k).val := by
  have h₁ : x^(4*k) * (stage k).val ≤ 7^(4*k) * (model k).val := by
    apply projection (Y := stage k) (m := 4*k) (by omega) _ _ first first_ap
      (fun _ h e => ⟨h, e⟩)
    · simp [U, P, Module.finrank_pi_fintype, Module.finrank_prod, mul_comm]
    · simp [U, P, K, ZMod.card, pow_mul]
  have h₂ : x^(6*k) * (finalStage k).val ≤ 7^(6*k) * (stage k).val := by
    apply projection (Y := finalStage k) (m := 6*k) (by omega) _ _ second second_ap
      (fun _ h e => ⟨h, e⟩)
    · simp [T, P, Module.finrank_pi_fintype, Module.finrank_prod, mul_comm]
    · simp [P, T, K, ZMod.card, pow_mul]
  have hd := discrete k
  rw [count_real] at hd
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 7^(10*k) by positivity)
  have hx := x_pos
  rw [show 10*k = 4*k+6*k by omega, pow_add, pow_add]
  calc
    _ = x^(4*k) * (x^(6*k) * (7^(4*k+6*k) * mass k)) := by rw [pow_add]; ring
    _ ≤ x^(4*k) * (7^(6*k) * (stage k).val) := by
      rw [← show 10*k = 4*k+6*k by omega]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hd (by positivity)).trans h₂) (by positivity)
    _ = 7^(6*k) * (x^(4*k) * (stage k).val) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ 7^(6*k))).trans_eq (by ring)

end Shannon.Five.Zero
