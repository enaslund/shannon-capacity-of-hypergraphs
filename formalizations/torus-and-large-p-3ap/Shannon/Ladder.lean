module

public import Shannon.PlaneIntegral
public import Shannon.Reservation

@[expose] public section

/-!
# A weighted sum of initial intervals

We let an additional constant payment continue up to the right
edge. This accounts for the other lift of a shared reading.
-/

namespace Shannon
noncomputable section
open Set MeasureTheory Alphabet Finset intervalIntegral

namespace Stream
variable (G P : Stream) {l r b : ℝ} {n : ℕ} {T W : ℕ → ℝ}

theorem cumulative_sum (hs : Monotone T)
    (hl : l ≤ T 0) (hr : T n ≤ r) (hz : W (n+1) = 0)
    (h₁ : ∀ i ≤ n, ∀ x ∈ Ioo l (T i), (b+W i)*P x ≤ G x)
    (h₂ : ∀ x ∈ Ioo l r, b*P x ≤ G x) :
    (∑ i ∈ range (n+1), (W i-W (i+1))*P.pay l (T i)) + b*P.pay l r ≤ G.pay l r := by
  have bound (a u v : ℝ) (h : u ≤ v) (hh : ∀ x ∈ Ioo u v, a*P x ≤ G x) :
      a*P.pay u v ≤ G.pay u v := by
    rw [pay,← intervalIntegral.integral_const_mul]
    exact G.bound h ((P.int _ _).const_mul _) hh
  have aux (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ range (k+1), (W i-W (i+1))*P.pay l (T i)) +
        (b+W (k+1))*P.pay l (T k) ≤ G.pay l (T k) := by
    induction k with
    | zero =>
      rw [sum_range_succ,sum_range_zero,zero_add]
      linarith only [bound _ _ _ hl (h₁ 0 hk)]
    | succ k ih =>
      rw [sum_range_succ]
      have he := bound (b+W (k+1)) (T k) (T (k+1)) (hs k.le_succ)
        (fun x hx => h₁ _ hk x ⟨(hl.trans (hs (Nat.zero_le k))).trans_lt hx.1,hx.2⟩)
      linarith only [ih (by omega),he,G.add l (T k) (T (k+1)),
        congrArg ((b+W (k+1))*·) (P.add l (T k) (T (k+1)))]
  have ha := aux n le_rfl
  rw [hz,add_zero] at ha
  have he := bound b (T n) r hr (fun x hx =>
    h₂ x ⟨(hl.trans (hs (Nat.zero_le n))).trans_lt hx.1,hx.2⟩)
  linarith only [ha,he,G.add l (T n) r,congrArg (b*·) (P.add l (T n) r)]

end Stream

namespace Row.Plane
open Shannon.Tree

def reserve (d : ℝ) (hd : d ∈ Icc (0:ℝ) 0.1) : Reserve :=
  ⟨shape,1.535,d,0.30,0,by norm_num,hd.1,by linarith [hd.2],by norm_num,le_rfl⟩

variable (e : Reserve)

def initial (x : ℝ) (b : Bool) := shape.width (e.bottom x b)
def final (x : ℝ) (b : Bool) := shape.width (e.roof x b)
def edge (x : ℝ) := shape.width (e.Y x)
def overlap (b : Bool) : ℝ := if b then 1 else 0

variable {e} {x d : ℝ} {b : Bool} {i n : ℕ}

lemma width_mono : StrictMono shape.width := by
  intro x y h
  exact add_lt_add_right (mul_lt_mul_of_pos_left h shape.bpos) _

lemma q_width (v) : q (shape.width v) = v := width_mono.injective (width_q _)

lemma initial_eq (he : e.p = shape) (x b) :
    initial e x b = if b then 0.1 else min 0.1 (edge e x-1.094) := by
  have ha : shape.width shape.A = 0.1 := width_q 0.1
  unfold initial Reserve.bottom Shape.start edge
  rw [he]
  cases b
  · rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,
      width_mono.monotone.map_min,ha]
    unfold Shape.width
    norm_num [shape]
    ring_nf
  exact ha

lemma final_eq (he : e.p = shape) (x b) :
    final e x b = if b then 2.094 else min (edge e x) 2.094 := by
  have ha : shape.width shape.top = 2.094 := last ▸ width_q _
  unfold final Reserve.roof edge
  rw [he]
  cases b
  · rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true,
      width_mono.monotone.map_min,ha]
  exact ha

variable [regime : Policy] (V : Prices)
def income (e : Reserve) (H : Family) (x : ℝ) (b : Bool) : Stream where
  cost z := 2*V.val full * e.bill V H x b (q z)
  pos z := mul_nonneg (mul_nonneg (by norm_num) (Box.letter.pos V).le) ((e.bill V H x b).pos _)
  int l r := by
    have hi := (e.bill V H x b).affine_int (1/1.094) (-(2/3)/1.094) l r (by norm_num)
    convert hi.const_mul (2*V.val full) using 1
    ext z
    rw [show q z = (1:ℝ)/1.094*z + -(2/3)/1.094 by unfold q; ring]

lemma outlay {H : Family} (h : initial e x b ≤ final e x b) :
    (income V e H x b).pay (initial e x b) (final e x b) ≤
      1.094*(2*V.val full)^2 * testPrice V (e.tests H) b x := by
  have hh := e.charge_le V H x b (width_mono.le_iff_le.mp h)
  have hp : 0 < V.val full := Box.letter.pos V
  simp only [income,Stream.pay]
  unfold q
  rw [intervalIntegral.integral_const_mul,
    integral_comp_sub_right (fun u => e.bill V H x b (u/1.094)),
    integral_comp_div (e.bill V H x b).cost (by norm_num : (1.094:ℝ) ≠ 0),
    smul_eq_mul]
  change 2*V.val full*(1.094*(∫ t in q (shape.width (e.bottom x b))..q (shape.width (e.roof x b)),
    e.bill V H x b t)) ≤ _
  rw [q_width,q_width]
  unfold Stream.pay at hh
  linarith only [mul_le_mul_of_nonneg_left hh hp.le]

end Row.Plane
end
end Shannon
