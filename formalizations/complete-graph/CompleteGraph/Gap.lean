module

public import CompleteGraph.Constant

@[expose] public section

/-!
# Strict separation at every finite alphabet

Use n+1 coordinates. The empty set occupies the doubled role. The
other role consists of the full initial n-set, and the pairs {i,n}
for i < n. Its two parts are independent of one another. The pairs
read as the complete n-letter graph. This single substitution at the
critical binary weight gives the stopping bound directly.
-/

noncomputable section
namespace Shannon.Complete
open Tensor Signed Target
open scoped NNReal

variable {n : ℕ}

private lemma unit_mass (a : ℝ) (i : Fin n) :
    (∏ j, (Binary.sun a).val.mass (unitWord i j)) = a.toNNReal^(n-1) := by
  have hm (j : Fin n) : (Binary.sun a).val.mass (unitWord i j) =
      if j = i then 1 else a.toNNReal := by
    by_cases h : j = i <;> simp [Binary.sun,Weighted.sun,unitWord,h]
  simp_rw [hm]
  rw [Finset.prod_ite]
  have hc : Finset.univ.filter (fun j => j ≠ i) = Finset.univ.erase i := by ext; simp
  simp [hc,Finset.card_erase_of_mem]

def scaledK (n : ℕ) [NeZero n] (b : ℝ) (hb : 0 < b) :=
  product (Binary.atom (b^(n-1)) (pow_pos hb _)) (graph n)

private def unitReading (n : ℕ) [NeZero n] (b : ℝ) (hb : 0 < b) :
    Weighted.Reading (scaledK n b hb).val (power (Binary.sun b) n).val where
  word x := unitWord x.2
  projects x y z h := ⟨trivial,unit_projects _ _ _ h⟩
  weights x := by
    change (∏ j, (Binary.sun b).val.mass (unitWord x.2 j)) = (b^(n-1)).toNNReal * 1
    rw [Real.toNNReal_pow hb.le,mul_one]
    exact unit_mass b (n:=n) x.2

theorem units (n : ℕ) [NeZero n] {b : ℝ} (hb : 0 < b) :
    b^(n-1) * k n ≤ F b ^ n := by
  let V := (global_exists (Binary.sun b)).some
  refine le_trans ?_ ((V.transport _ _ (unitReading n b hb)).trans
    (power_le V (Binary.sun b) n))
  unfold scaledK
  rw [V.multiply _ _ (product _ _) rfl, Binary.atom_price]
  exact mul_le_mul_of_nonneg_left (k_le V n) (pow_pos hb _).le

private def stop (n : ℕ) [NeZero n] (b : ℝ) (hb : 0 < b) :=
  pair true (Binary.atom (b^(n+1)) (pow_pos hb _))
    (pair false (scaledK n b hb) (Binary.atom b hb))

private def block : Unit ⊕ (Unit × Fin n) ⊕ Unit → (Fin n → Fin 2) × Fin 2
  | .inl _ => (fun _ => 0, 0)
  | .inr (.inl x) => (unitWord x.2, 1)
  | .inr (.inr _) => (fun _ => 1, 0)

private lemma full_single (x : Fin n) [Nontrivial (Fin n)] :
    (∃ j, ¬S2 (unitWord x j) 1 1) ∧ (∃ j, ¬S2 1 (unitWord x j) 1) ∧
      ∃ j, ¬S2 1 1 (unitWord x j) := by
  obtain ⟨j,hj⟩ := exists_ne x
  exact ⟨⟨j,by simp [S2,unitWord,hj]⟩,⟨j,by simp [S2,unitWord,hj]⟩,
    ⟨j,by simp [S2,unitWord,hj]⟩⟩

set_option maxHeartbeats 1000000 in
private def stopReading (n : ℕ) [NeZero n] [Nontrivial (Fin n)] (b : ℝ) (hb : 0 < b) :
    Weighted.Reading (stop n b hb).val
      (product (power (Binary.sun b) n) (Binary.sun b)).val where
  word := block
  projects := by
    change ∀ x y z : Unit ⊕ (Unit × Fin n) ⊕ Unit,
      (∀ j, S2 ((block x).1 j) ((block y).1 j) ((block z).1 j)) ∧
       S2 (block x).2 (block y).2 (block z).2 → _
    rintro (_ | (⟨_,x⟩ | _)) (_ | (⟨_,y⟩ | _)) (_ | (⟨_,z⟩ | _)) ⟨h,e⟩ <;>
      simp only [block,stop,pair,scaledK,Signed.product,graph,Binary.atom,Weighted.pair,
        Weighted.prod,Weighted.atom,true_and] at h e ⊢
    all_goals try trivial
    all_goals try exact unit_projects _ _ _ h
    all_goals try exact (by unfold S2; decide : ¬S2 0 1 1) (h 0) |>.elim
    all_goals first
      | simpa [S2, unitWord] using h x
      | simpa [S2, unitWord] using h y
      | simpa [S2, unitWord] using h z
      | exact (not_forall.mpr (full_single x).1 h).elim
      | exact (not_forall.mpr (full_single y).2.1 h).elim
      | exact (not_forall.mpr (full_single z).2.2 h).elim
  weights := by
    rintro (_ | (⟨_,x⟩ | _))
    · change (∏ _ : Fin n, b.toNNReal) * b.toNNReal = (b^(n+1)).toNNReal
      rw [Real.toNNReal_pow hb.le]
      simp [pow_succ]
    · change (∏ j, (Binary.sun b).val.mass (unitWord x j)) * 1 = (b^(n-1)).toNNReal * 1
      rw [Real.toNNReal_pow hb.le, mul_one, mul_one]
      exact unit_mass b (n:=n) x
    · change (∏ _ : Fin n, (1:ℝ≥0)) * b.toNNReal = b.toNNReal
      simp


/-- A single n+1 position substitution. -/
theorem stopping (n : ℕ) [NeZero n] [Nontrivial (Fin n)] {b : ℝ} (hb : 0 < b) :
    (b^(n-1) * k n + b) * F (b^(n+1) / (b^(n-1) * k n + b)) ≤ F b ^ (n+1) := by
  let V := (global_exists (Binary.sun b)).some
  have hy := add_pos (mul_pos (pow_pos hb (n-1)) (k_pos n)) hb
  have hx := pow_pos hb (n+1)
  refine (mul_le_mul_of_nonneg_left (F_le V _) hy.le).trans ?_
  rw [← S_scale V _ _ hx.le hy]
  have h : V.val (stop n b hb) ≤ F b ^ (n+1) := by
    refine (V.transport _ _ (stopReading n b hb)).trans ?_
    rw [V.multiply _ _ (product _ _) rfl, pow_succ]
    exact mul_le_mul_of_nonneg_right (power_le V (Binary.sun b) n) (V.pos _).le
  refine le_trans (s_pair V hx hy ?_ ?_) h
  · exact (Binary.atom_price V _ _).ge
  · rw [V.additive _ _ (pair false _ _) rfl, Binary.atom_price]
    unfold scaledK
    rw [V.multiply _ _ (product _ _) rfl, Binary.atom_price]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (k_le V n) (pow_pos hb _).le) _

/-- The gap kₙ + c₃^(2-n) ≤ c₃ for n ≥ 2, in real notation. -/
theorem gap (hn : 2 ≤ n) {b : ℝ} (hc : c₃ = (b : EReal)) :
    k n + 1 / b^(n-2) ≤ b := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) :=
    ⟨⟨⟨0,by omega⟩,⟨1,hn⟩,fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩⟩
  have hb := zero_lt_one.trans_le (EReal.coe_le_coe_iff.mp (one_le_c₃.trans_eq hc))
  have h := stopping n hb
  rw [show F b = b from (least_fixed hc).1] at h
  have hy := add_pos (mul_pos (pow_pos hb (n-1)) (k_pos n)) hb
  have hx := pow_pos hb (n+1)
  have hfix : F (b^(n+1) / (b^(n-1) * k n + b)) = b^(n+1) / (b^(n-1) * k n + b) :=
    le_antisymm ((le_div_iff₀ hy).mpr (by rwa [mul_comm])) (le_F _)
  have hi := (le_div_iff₀ hy).mp (show b ≤ _ from (least_fixed hc).2 hfix)
  have alg : b * (b^(n-1) * k n + b) = b^n * (k n + 1 / b^(n-2)) := by
    rw [mul_add,← mul_assoc, ← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n),mul_add]
    congr 1
    rw [← sq,← mul_div_assoc,mul_one, eq_div_iff (pow_pos hb _).ne',← pow_add,
      Nat.add_sub_of_le hn]
  rw [alg, pow_succ] at hi
  exact le_of_mul_le_mul_left hi (pow_pos hb _)

theorem k_le_card (n : ℕ) [NeZero n] : k n ≤ n := by
  apply capacity_le (Nat.cast_nonneg _)
  intro d _ ι f w hw
  have h := Fintype.card_le_of_injective w (hw.injective diag)
  simpa [Fintype.card_fun] using (Nat.cast_le (α := ℝ)).mpr h

theorem k_one : k 1 = 1 :=
  le_antisymm (by simpa using k_le_card 1) (one_le_k _)

theorem two_le_k_two : 2 ≤ k 2 := by
  have h : IsCode (K 2) (fun i : Fin 2 => fun _ : Fin 1 => i) := by unfold IsCode K; decide
  simpa [k] using h.card_le_capacity_pow diag (by decide)

theorem k_two : k 2 = 2 :=
  le_antisymm (by simpa using k_le_card 2) two_le_k_two

/-- Strictness requires no prior finite upper bound on c₃. -/
theorem k_strict_step (n : ℕ) [NeZero n] : k n < k (n+1) := by
  by_cases hn : 2 ≤ n
  · by_contra! he
    have hf := le_antisymm ((F_step n).trans he) (le_F _)
    have hc := le_antisymm ((fixed_iff_c₃_le (k_pos n).le).mp hf) (k_le_c₃ n)
    exact (lt_add_of_pos_right (k n) (one_div_pos.mpr (pow_pos (k_pos n) _))).not_ge
      (gap hn hc)
  · have : n = 1 := by have := NeZero.ne n; omega
    subst n
    rw [k_one]
    exact one_lt_two.trans_le two_le_k_two

theorem k_lt_c₃ (n : ℕ) [NeZero n] : (k n : EReal) < c₃ :=
  (EReal.coe_lt_coe_iff.mpr (k_strict_step n)).trans_le (k_le_c₃ (n+1))

theorem k_strict {n m : ℕ} (hn : 0 < n) (hnm : n < m) : k n < k m := by
  have : NeZero n := ⟨hn.ne'⟩
  exact (k_strict_step n).trans_le (k_mono (Nat.succ_pos n) hnm)

end Shannon.Complete
