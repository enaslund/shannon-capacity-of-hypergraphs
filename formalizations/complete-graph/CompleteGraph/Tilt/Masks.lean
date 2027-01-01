module

public import Shannon.FlowerProduct
public import CompleteGraph.Weighted

@[expose] public section

/-!
# The six sites at a common weight

The six singleton masks, full mask and two families of triples have
respective weights 6t, t⁶, 10t³, 10t³. The price of this four-letter
quotient is used both as a lower bound inside the product and as the
cost of an auxiliary input elsewhere.
-/

noncomputable section
namespace Shannon.Complete.Tilt
open Tensor Target Region Flower
open scoped NNReal

variable {T : Graph} {V : Global T} {t : ℝ}

def shell (V : Global T) (t : ℝ) := Schedule.shellCost V (6*t) (t^6) (10*t^3)
def mass (t : ℝ) (x : ℕ) := t^x.bitIndices.length

theorem bounds (V : Global T) (ht : 1 ≤ t) (hu : t ≤ 2) :
    1 ≤ shell V t ∧ shell V t ≤ 256 := by
  let w : Fin 4 → ℝ := ![6*t,t^6,10*t^3,10*t^3]
  have hz : 0 < t := zero_lt_one.trans_le ht
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    fin_cases i <;> simp [w] <;> positivity
  refine ⟨le_trans ?_ (Schedule.shell.lower V w 0),(Schedule.shell.upper V hw).trans ?_⟩
  · change 1 ≤ 6*t
    linarith
  · simp [w,Fin.sum_univ_four]
    linarith only [hu,pow_le_pow_left₀ hz.le hu 6,pow_le_pow_left₀ hz.le hu 3]

theorem odd (V : Global T) (ht : 0 < t) :
    Mask.Pay V (mass t) Mask.odd (shell V t) := by
  have hw (i) : 0 < mass t i := pow_pos ht _
  have h (l : List ℕ) (n : ℕ) (a : ∀ x ∈ l, x.bitIndices.length = n) :
      (l.map (mass t)).sum = l.length * (t^n) := by
    have e : l.map (mass t) = List.replicate l.length (t^n) :=
      (List.map_congr_left (fun x hx => congrArg (t ^ ·) (a x hx))).trans List.map_const'
    rw [e,List.sum_replicate,nsmul_eq_mul]
  have f : (Mask.first.map (mass t)).sum = 6*t := by
    rw [h _ 1 (by decide +kernel),pow_one]
    norm_num [Mask.first]
  have e : mass t 63 = t^6 := congrArg (t ^ ·) (by decide +kernel : (Nat.bitIndices 63).length = 6)
  have l : (Seeds.third.map (mass t)).sum = 10*t^3 := by
    rw [h _ 3 (by decide +kernel)]
    norm_num [Seeds.third]
  have r : (Mask.last.map (mass t)).sum = 10*t^3 := by
    rw [h _ 3 (by decide +kernel)]
    norm_num [Mask.last,Seeds.third]
  have a := Mask.row V hw (l := Mask.first) (by decide +kernel)
  have c := Mask.row V hw (l := Seeds.third) (by decide +kernel)
  have d := Mask.row V hw (l := Mask.last) (by decide +kernel)
  have b := Mask.single V (hw 63)
  rw [f] at a
  rw [e] at b
  rw [l] at c
  rw [r] at d
  exact a.shell b c d (by decide +kernel)

/-- A componentwise increase of the positive weights of a witness is allowed. -/
theorem increase {l : List ℕ} {w u : ℕ → ℝ} {a : ℝ}
    (h : Mask.Pay V w l a) (p : ∀ x ∈ l, w x ≤ u x) : Mask.Pay V u l a := by
  obtain ⟨ha,X,hX,⟨f⟩⟩ := h
  let K : Model X.val.Letter := ⟨X.val.H,X.val.diag⟩
  let v (i : X.val.Letter) := (X.val.mass i : ℝ)
  let y (i : X.val.Letter) := u (f.f i)
  have hv : ∃ i, 0 < v i := by
    obtain ⟨i,hi⟩ := X.property
    exact ⟨i,hi⟩
  have le (i) : v i ≤ y i := (f.wt i).symm.trans_le (p _ (f.member i))
  have hy : ∃ i, 0 < y i := ⟨hv.choose,hv.choose_spec.trans_le (le _)⟩
  have hy' (i) : 0 ≤ y i := (NNReal.coe_nonneg _).trans (le i)
  have lower : V.val X ≤ K.price V v := by
    rw [K.eq V hv]
    exact V.transport _ _ ⟨id,fun _ _ _ h => h,fun i => Real.toNNReal_coe⟩
  have : Nonempty X.val.Letter := ⟨hv.choose⟩
  have e := (hX.trans lower).trans (K.mono V hy' le)
  rw [K.eq V hy] at e
  exact ⟨ha,_,e,⟨f.f,f.member,f.lift,fun i => (Real.coe_toNNReal _ (hy' i)).symm⟩⟩

theorem layer {l : List ℕ} {a : ℝ} (h : Mask.Pay V Mask.unit l a)
    (ht : 1 ≤ t) (n : ℕ) (he : ∀ x ∈ l, n ≤ x.bitIndices.length) :
    Mask.Pay V (mass t) l (t^n * a) := by
  have z : 0 < t := zero_lt_one.trans_le ht
  apply increase (w := fun _ => t^n)
  · exact Has.scaled h (pow_pos z n) id (fun _ h => h)
      (fun _ _ _ _ _ _ h => h) (fun _ _ => (mul_one _).symm)
  · exact fun x hx => pow_le_pow_right₀ ht (he x hx)

end Shannon.Complete.Tilt
