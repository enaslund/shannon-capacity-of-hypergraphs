module

public import Shannon.Arcs

@[expose] public section

/-!
# The common coefficient for intervals and pairs of arcs

Each arc has its own affine change of variables. The exceptional
endpoint and middle portions have the same physical width on each
lift, so a single probe applies to both.
-/

namespace Shannon.Probe
noncomputable section
open Set MeasureTheory Alphabet Row

structure Extension where
  l : ℝ
  e : ℝ
  hl : 0 ≤ l
  he : 0 < e
  short : 2*e ≤ 1-l/2

namespace Extension
variable (D : Extension)

def U := 1+D.l/2
def left (j : ℝ) := D.l*(1-j)

lemma length : D.U+D.e < 2 := by unfold U; linarith [D.short,D.he]
lemma total : D.U + (D.U-D.l) = 2 := by unfold U; ring

lemma widths {j} (hj : j=0 ∨ j=1) :
    0 ≤ D.left j ∧ 2*D.e ≤ D.U - D.left j := by
  rcases hj with rfl|rfl <;> unfold U left <;> constructor <;> linarith [D.hl,D.short]

variable [regime : Policy] {V : Prices} (P : Probe V) (k c : ℝ)

def cell (j z : ℝ) (x : P.base) :=
  ((z-D.left j)/(D.U-D.left j),x) ∈ P.start (D.e/(D.U-D.left j)) k c

def layer (j : ℝ) : Set (ℝ × P.base) :=
  {x | D.cell P k c j (2*(x.1-j)) x.2}

def W := D.layer P k c 0 ∪ D.layer P k c 1

lemma open_layer (j : ℝ) : IsOpen (D.layer P k c j) :=
  (P.start_open _ _ _).preimage
    (show Continuous (fun x : ℝ × P.base =>
      ((2*(x.1-j)-D.left j)/(D.U-D.left j),x.2)) by fun_prop)

lemma op : IsOpen (D.W P k c) := (D.open_layer P k c 0).union (D.open_layer P k c 1)

variable {D P k c} {j z : ℝ} {x : P.base}

lemma range (hj : j=0 ∨ j=1) (h : D.cell P k c j z x) :
    z ∈ Ioo (D.left j) (D.U+D.e) ∧ x ∈ P.base.support := by
  have hw : 0 < D.U - D.left j := by linarith [(D.widths hj).2,D.he]
  obtain ⟨⟨h₁,h₂⟩,a⟩ := P.start_range (div_pos D.he hw)
    ((div_le_iff₀ hw).mpr (by linarith [(D.widths hj).2])) h
  change 0 < (z-D.left j)/(D.U-D.left j) at h₁
  change (z-D.left j)/(D.U-D.left j) < _ at h₂
  field_simp at h₁ h₂
  exact ⟨⟨by linarith,by linarith⟩,a⟩

lemma call {b : Bool} (hj : j=0 ∨ j=1) (h : D.cell P k c j z x)
    (hb : if b then D.U < z else z < D.left j+2*D.e) :
    (k*((z-(if b then D.U else D.left j))/D.e)+c,x) ∈ P.sets b := by
  have hw : 0 < D.U - D.left j := by linarith [(D.widths hj).2,D.he]
  have h₁ : 2*(D.e/(D.U-D.left j)) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hw,one_mul]; exact (D.widths hj).2
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hb ⊢
  · have hl : (z-D.left j)/(D.U-D.left j) < 2*(D.e/(D.U-D.left j)) := by
      rw [←mul_div_assoc,div_lt_div_iff_of_pos_right hw]; linarith
    rcases h with (⟨_,a⟩|⟨⟨a,_⟩,_⟩)|⟨⟨a,_⟩,_⟩
    · simpa only [div_div_div_cancel_right₀ hw.ne'] using a
    · exact (not_lt.mpr hl.le a).elim
    exact (not_lt.mpr (hl.le.trans h₁) a).elim
  have hl : 1 < (z-D.left j)/(D.U-D.left j) := (one_lt_div hw).mpr (by linarith)
  rcases h with (⟨⟨_,a⟩,_⟩|⟨⟨_,a⟩,_⟩)|⟨_,a⟩
  · exact (not_lt.mpr (h₁.trans hl.le) a).elim
  · exact (not_lt.mpr hl.le a).elim
  have he : ((z-D.left j)/(D.U-D.left j)-1)/(D.e/(D.U-D.left j)) = (z-D.U)/D.e := by
    have := D.he
    field_simp
    ring
  exact he ▸ a

def K (D : Extension) (P : Probe V) (k c : ℝ) :=
  Prod.map (rep 0) id ⁻¹' D.W P k c

lemma form {x : UnitAddCircle × P.base} (h : x ∈ D.K P k c) :
    ∃ i a, (i=0 ∨ i=1) ∧ D.cell P k c i a x.2 ∧
      a ∈ Ioo (0:ℝ) 2 ∧ angle (a/2+i) = x.1 ∧ rep 0 (2 • x.1) = a := by
  obtain ⟨i,hi,ha⟩ : ∃ i, (i=0 ∨ i=1) ∧ D.cell P k c i (2*(rep 0 x.1-i)) x.2 := by
    rcases h with h|h
    · exact ⟨0,.inl rfl,h⟩
    exact ⟨1,.inr rfl,h⟩
  let a := 2*(rep 0 x.1-i)
  have ht : a ∈ Ioo (0:ℝ) 2 :=
    ⟨(D.widths hi).1.trans_lt (range hi ha).1.1,(range hi ha).1.2.trans D.length⟩
  refine ⟨i,a,hi,ha,ht,by rw [show a/2+i=rep 0 x.1 by unfold a; ring,angle_rep],?_⟩
  have hh : angle a = 2 • x.1 := by
    have h₁ : angle (2*i) = 0 := by rcases hi with rfl|rfl <;> simp [angle_two]
    unfold a
    rw [mul_sub,two_mul,map_sub,h₁,sub_zero,map_add,angle_rep,two_smul]
  rw [← hh,rep_angle ⟨ht.1,by linarith [ht.2]⟩]

lemma sub : D.K P k c ⊆ arcs D.l (D.U+D.e) (D.U+D.e) ×ˢ P.base.support := by
  intro x h
  obtain ⟨i,a,hi,ha,ht,hx,-⟩ := form h
  obtain ⟨⟨h₁,h₂⟩,hb⟩ := range hi ha
  refine ⟨?_,hb⟩
  rcases hi with rfl|rfl <;> unfold left at h₁
  · exact .inl ⟨a/2+0,⟨by linarith,by linarith⟩,hx⟩
  exact .inr ⟨a/2+1,⟨by linarith,by linarith⟩,hx⟩

lemma convex {x y z : UnitAddCircle × P.base} (h : inside (D.K P k c) x y z) :
    2*rep 0 (2 • y.1) ≤ rep 0 (2 • x.1) + rep 0 (2 • z.1) := by
  obtain ⟨i,a,hi,ha,h₁,hx,hx'⟩ := form h.1
  obtain ⟨j,b,hj,hb,h₂,hz,hz'⟩ := form h.2.2.1
  obtain ⟨l,t,hl,ht,h₃,hy,hy'⟩ := form h.2.1
  rw [hx',hy',hz']
  by_contra! hn
  obtain ⟨he,hk⟩ := Law.indices hi hj hl h₁.1 h₂.1 h₃.2 hn (by
    rw [map_add,hx,hz,map_add,hy]
    exact congrArg Prod.fst h.2.2.2)
  unfold twice at he
  have hc : D.left i + D.left j = 2*D.U-2 := by
    rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold left U <;> ring
  have h₄ := (range hi ha).1.1
  have h₅ := (range hj hb).1.1
  have h₆ := (range hl ht).1.2
  apply P.mixed _ (call (b := false) hi ha (by simp only [Bool.false_eq_true,ite_false]; linarith))
    (call (b := true) hl ht (by simp only [ite_true]; linarith))
    (call (b := false) hj hb (by simp only [Bool.false_eq_true,ite_false]; linarith))
    (congrArg Prod.snd h.2.2.2)
  apply le_of_eq
  simp only [Bool.false_eq_true,ite_true,ite_false]
  linear_combination (k/D.e) * he - (k/D.e) * hc

lemma rank (ok : regime.split) :
    Tested (inside (D.K P k c)) fun x y z => (2^0 : ℕ) • x.1 = (2^0 : ℕ) • y.1 ∧
      rep 0 x.1 = rep 0 y.1 ∧ rep 0 x.1 = rep 0 z.1 := by
  let g (x : UnitAddCircle × P.base) := rep 0 (2 • x.1)
  have hh : Measurable g := by unfold g; fun_prop
  have h : Tested (inside (D.K P k c)) (fun x y z =>
      inside (D.K P k c) x y z ∧ g x = g y ∧ g y = g z) :=
    (Staged.measure g hh fun _ _ _ h => convex h).tested
  apply h.trans
  apply Tested.check ok (AddMonoidHom.fst _ _) measurable_fst 1 univ MeasurableSet.univ
    (by simp)
  · rintro x y z ⟨_,he,_⟩ _
    have h := congrArg angle he
    simp only [g,angle_rep] at h
    exact h
  apply Tested.done
  rintro x y z ⟨⟨⟨_,_,_,he⟩,_⟩,hh⟩
  have a : x.1 = y.1 := hh (mem_univ _)
  have b : x.1 + z.1 = y.1 + y.1 := congrArg Prod.fst he
  rw [a] at b
  rw [a,add_left_cancel b]
  exact ⟨rfl,rfl,rfl⟩

end Extension
end
end Shannon.Probe
