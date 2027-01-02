module

public import Shannon.Reading

@[expose] public section

/-!
# Zero-sum tests

A family of masks has a real input. Three inputs of nonpositive
sum must exclude a zero sum of the three words. The two possible
uses of a divided column have exactly the same obligation after
changing the sign and the parameter of the middle word.
-/

namespace Shannon.Row
noncomputable section
open Set Shannon.Tree

abbrev Family := ℝ → Set Tree

def Safe (F : Family) : Prop :=
  ∀ ⦃x y z : ℝ⦄ ⦃X Y Z : Tree⦄,
    X ∈ F x → Y ∈ F y → Z ∈ F z → x + y + z ≤ 0 → X + Y + Z ≠ 0

def inclined (k : ℝ) (x : ℝ) : Tree
  | [] => angle x
  | false :: _ => 0
  | true :: t => inclined k (k*x) t

def tilt (k : ℝ) : ℝ →+ Tree where
  toFun := inclined k
  map_zero' := by
    funext l
    induction l with
    | nil => exact map_zero angle
    | cons b t ih =>
      cases b
      · rfl
      · simpa [inclined] using ih
  map_add' x y := by
    funext l
    induction l generalizing x y with
    | nil => exact map_add angle x y
    | cons b t ih =>
      cases b
      · exact (add_zero (0 : UnitAddCircle)).symm
      · simpa [inclined,mul_add] using ih (k*x) (k*y)

structure Law where
  B : ℝ
  D : ℝ
  α : ℝ
  κ : ℝ
  g : ℝ
  d : ℝ
  K : ℝ
  η : ℝ
  E : ℝ
  k : ℝ
  Bpos : 0 ≤ B
  Dpos : 0 < D
  Dsmall : 3*D < 2
  apos : 0 ≤ α
  kpos : 0 ≤ κ
  gpos : 0 ≤ g
  dpos : 0 < d
  dsmall : 3*d < 1
  eta : 0 ≤ η

namespace Law
variable (p : Law)

def β := 2/3+p.D
def b (q : ℝ) := p.β + p.B*q
def A (q : ℝ) := -1/3-p.d-p.g*q
def L (q : ℝ) := p.b q-p.A q
def C := 5/4+p.E
def Φ (q r : ℝ) := p.C/3+p.K*(r+1/3)+p.η*q
def μ := p.α/p.D
def fee (q t : ℝ) := p.μ*t - p.α + p.κ*q
def rebate (q t : ℝ) := 2*p.α - p.μ*t + p.κ*q

def Δ := 2*p.B+2*p.E-5/2-6*p.D
def lam := (1+p.Δ)/2

def shear : ℝ →+ Tree := (tilt p.k).comp (AddMonoidHom.mulLeft p.lam)
def move (q : ℝ) (X : Tree) := X + p.shear q

@[simp] lemma shear_head (q) : head (p.shear q) = angle (p.lam*q) := rfl
@[simp] lemma shear_left (q) : branch false (p.shear q) = 0 := rfl

lemma shear_right (q) : branch true (p.shear q) = p.shear (p.k*q) := by
  change inclined p.k (p.k*(p.lam*q)) = inclined p.k (p.lam*(p.k*q))
  rw [mul_left_comm]

@[fun_prop] lemma continuous_shear : Continuous p.shear := by
  apply continuous_pi
  intro l
  change Continuous (fun x => inclined p.k (p.lam*x) l)
  suffices h : Continuous fun x => inclined p.k x l from h.comp (by fun_prop)
  induction l with
  | nil => exact angle_cont
  | cons b t ih =>
    cases b
    · exact continuous_const
    · exact ih.comp (continuous_const.mul continuous_id)

lemma move_sum {q r s : ℝ} {X Y Z : Tree} (h : q+r+s=0) (e : X+Y+Z=0) :
    p.move q X + p.move r Y + p.move s Z = 0 := by
  unfold move
  rw [show X + p.shear q + (Y + p.shear r) + (Z + p.shear s) =
     X+Y+Z + (p.shear q + p.shear r + p.shear s) by abel,
     ← map_add,← map_add,h,e,map_zero,add_zero]

lemma mu_nonneg : 0 ≤ p.μ := div_nonneg p.apos p.Dpos.le

lemma b_mono : Monotone p.b :=
  fun _ _ h => add_le_add_right (mul_le_mul_of_nonneg_left h p.Bpos) _

lemma A_anti : Antitone p.A :=
  fun _ _ h => sub_le_sub_left (mul_le_mul_of_nonneg_left h p.gpos) _

lemma L_mono : Monotone p.L :=
  fun _ _ h => sub_le_sub (p.b_mono h) (p.A_anti h)

lemma fee_sum {x y z r s t : ℝ} (h : x+y+z ≤ 0) (e : r+s+t ≤ 3*p.D) :
    p.fee x r + p.fee y s + p.fee z t ≤ 0 := by
  have h₁ := mul_le_mul_of_nonneg_left e p.mu_nonneg
  have h₂ := mul_nonpos_of_nonneg_of_nonpos p.kpos h
  have ha : p.μ * p.D = p.α := div_mul_cancel₀ _ p.Dpos.ne'
  unfold fee
  linarith

/-- A test in the auxiliary subtree at an upper edge. -/
def charge (H : Family) (q r : ℝ) (Z : Tree) :=
  p.b q - r < 3*p.D → (2 : ℕ) • Z ∈ H (p.fee q (p.b q-r))

/-- Ordinary next letter, expressed relative to the top of its row. -/
def Leg (H F : Family) (q v : ℝ) (X : Tree) :=
  ∃ r : ℝ, head X = angle r ∧ p.b q - r ∈ Ioo 0 v ∧
    p.charge H q r (branch false X) ∧ p.move r (branch true X) ∈ F r

def Stop (H F : Family) (q v a : ℝ) (X : Tree) :=
  ∃ r : ℝ, head X = angle r ∧ p.b q - r ∈ Ioo 0 v ∧
    p.charge H q r (branch false X) ∧
    (a ≤ p.b q - r → p.move r (branch true X) ∈ F r)

def request (q t : ℝ) := t-2*p.β+p.B*q

/-- The other two letters can have a combined deficit up to w.
At a matching letter, either rebut this on the auxiliary group or
pass their negated sum to the continuation. -/
def Covers (H F : Family) (q w : ℝ) (Z : Tree) :=
  ∀ t ∈ Ioo 0 w, head Z = angle (p.request q t) →
    (t < 3*p.D ∧ (2 : ℕ) • branch false Z ∈ H (p.rebate q t)) ∨
    p.move (p.request q t) (branch true Z) ∈ F (p.request q t)

def Guards (H F : Family) (q w l : ℝ) (Z : Tree) :=
  ∀ t ∈ Ioo 0 w, head Z = angle (p.request q t) →
    (t < 3*p.D ∧ (2 : ℕ) • branch false Z ∈ H (p.rebate q t)) ∨
    (l ≤ t ∧ p.move (p.request q t) (branch true Z) ∈ F (p.request q t))

variable {p} {H F : Family} {x y z u v w : ℝ} {X Y Z : Tree}

lemma rebut' (hh : Safe H) (hf : Safe F) {i j l : ℝ}
    (ha : p.Stop H F x u i X) (hb : p.Stop H F y v j Y) (hc : p.Guards H F z w l Z)
    (hs : x+y+z=0) (hw : u+v ≤ w)
    (h₁ : i ≤ 0 ∨ i+v ≤ l) (h₂ : j ≤ 0 ∨ j+u ≤ l) : X+Y+Z ≠ 0 := by
  intro he
  obtain ⟨r,hr,⟨hr₀,hr₁⟩,ha,ha'⟩ := ha
  obtain ⟨s,hs',⟨hs₀,hs₁⟩,hb,hb'⟩ := hb
  let t := p.b x - r + (p.b y - s)
  have ht : t ∈ Ioo 0 w := ⟨add_pos hr₀ hs₀, (add_lt_add hr₁ hs₁).trans_le hw⟩
  have hq : r+s+p.request z t=0 := by
    unfold request t b
    linear_combination p.B * hs
  have hz : head Z = angle (p.request z t) := by
    have h := congrArg head he
    rw [map_add,map_add,hr,hs',map_zero,←map_add] at h
    apply add_left_cancel (a := angle (r+s))
    rw [h,←map_add,hq,map_zero]
  rcases hc t ht hz with ⟨h,c⟩|⟨hl,c⟩
  · have hd : p.fee x (p.b x-r) + p.fee y (p.b y-s) + p.rebate z t ≤ 0 := by
      unfold fee rebate t
      apply le_of_eq
      linear_combination p.κ*hs
    have hl : branch false X + branch false Y + branch false Z = 0 := by
      simpa only [map_add,map_zero] using congrArg (branch false) he
    apply hh (ha (by unfold t at h; linarith)) (hb (by unfold t at h; linarith)) c hd
    rw [←smul_add,←smul_add,hl,smul_zero]
  · unfold t at hl
    exact hf (ha' (by rcases h₁ with h|h <;> linarith))
      (hb' (by rcases h₂ with h|h <;> linarith)) c hq.le (p.move_sum hq (by
      simpa only [map_add,map_zero] using congrArg (branch true) he))

lemma Leg.stop (h : p.Leg H F x u X) (i : ℝ) : p.Stop H F x u i X := by
  obtain ⟨r,a,b,c,d⟩ := h
  exact ⟨r,a,b,c,fun _ => d⟩

lemma Stop.leg {i : ℝ} (h : p.Stop H F x u i X) (hi : i ≤ 0) : p.Leg H F x u X := by
  obtain ⟨r,a,b,c,d⟩ := h
  exact ⟨r,a,b,c,d (hi.trans b.1.le)⟩

lemma rebut (hh : Safe H) (hf : Safe F)
    (ha : p.Leg H F x u X) (hb : p.Leg H F y v Y) (hc : p.Covers H F z w Z)
    (hs : x+y+z=0) (hw : u+v ≤ w) : X+Y+Z ≠ 0 :=
  rebut' hh hf (ha.stop 0) (hb.stop 0)
    (l := 0) (w := w) (fun _ ht he => (hc _ ht he).imp_right (fun e => ⟨ht.1.le,e⟩))
    hs hw (.inl le_rfl) (.inl le_rfl)

end Law
end
end Shannon.Row
