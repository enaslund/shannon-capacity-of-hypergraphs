module

public import Shannon.Ladder

@[expose] public section

namespace Shannon.Row.Plane
noncomputable section
open Set MeasureTheory Alphabet Finset

variable [regime : Policy] (V : Prices)
  {H : Family} {x s : ℝ} {b : Bool} {n : ℕ} {e : Reserve}

/-- At an endpoint of a layer the associated fee is 0.6-0.3*u. -/
structure Schedule (H : Family) (n : ℕ) (b : Bool) (u W : ℕ → ℝ) : Prop where
  growing : Monotone u
  low : u 0 = 0
  high : u n = 3 ∨ n = 0
  full : W 0 = 1
  empty : W (n+1) = 0
  dec : ∀ i ≤ n, W (i+1) ≤ W i
  range : ∀ i ≤ n, W i ∈ Icc (0:ℝ) 1
  feasible : ∀ i ≤ n, i ≠ 0 → overlap b + W i ≤ testPrice V H b (0.6-0.3*u i)

def limit (e : Reserve) (x z : ℝ) := edge e x-1.094*e.D*(3-z)

omit regime in
lemma top_limit (e : Reserve) (x) : limit e x 3 = edge e x := by simp [limit]

lemma full_price {H : Family} (hp : e.p = shape) (x b)
    {z : ℝ} (hz : z ∈ Ioo (initial e x b) (final e x b)) :
    overlap b * price V z ≤ income V e H x b z := by
  cases b
  · rw [show overlap false = 0 by rfl,zero_mul]
    exact (income V _ _ _ _).pos _
  rw [show overlap true = 1 by rfl,one_mul]
  rw [initial_eq hp,final_eq hp] at hz
  have hc : q z ∈ Ioo e.p.A e.p.top := by
    rw [hp,←qA,←last]
    exact ⟨q_mono hz.1,q_mono hz.2⟩
  have hh := e.bill_extra V H x hc
  rw [hp] at hh
  exact hh

variable {V} {u W : ℕ → ℝ}

lemma Schedule.price (S : Schedule V H n b u W) (hm : Monotone H)
    (hp : e.p = shape) (ha : e.α = 0.30) (hk : e.κ = 0) {i : ℕ} (hi : i ≤ n)
    {z} (hz : z ∈ Ioo (initial e x b) (min (limit e x (u i)) 2.094)) :
    (overlap b + W i)*Plane.price V z ≤ income V e H x b z := by
  obtain ⟨hl,hu⟩ := hz
  have hn : u i ≤ 3 := by
    rcases S.high with h|rfl
    · exact (S.growing hi).trans_eq h
    rw [show i=0 by omega,S.low]
    norm_num
  have h₁ := (lt_min_iff.mp hu).1
  have h₂ := (lt_min_iff.mp hu).2
  have h₃ : z < edge e x := by
    unfold limit at h₁
    linarith [mul_nonneg e.dp (sub_nonneg.mpr hn)]
  have h₄ : q z ∈ Ioo (e.bottom x b) (min (e.Y x) e.p.top) := by
    refine ⟨?_,lt_min ?_ ?_⟩
    · exact (q_width _).symm.trans_lt (q_mono hl)
    · exact (q_mono h₃).trans_eq (q_width _)
    · rw [hp,← last]; exact q_mono h₂
  have h₅ : e.D*(3-u i) < e.Y x-q z := by
    unfold limit edge Shape.width at h₁
    change z < 2/3+1.094*e.Y x-1.094*e.D*(3-u i) at h₁
    unfold q
    rw [lt_sub_comm,div_lt_iff₀ (by norm_num : (0:ℝ)<1.094)]
    linarith
  have h₆ : overlap b + W i ≤ if b then 2 else 1 := by
    unfold overlap; split <;> linarith [(S.range i hi).2]
  have h₇ : 0 ≤ overlap b + W i := by
    unfold overlap; split <;> linarith [(S.range i hi).1]
  have hh := e.bill_bound V H x b h₄ h₇
  rw [hp] at hh
  apply hh _ (fun _ => h₆)
  intro ht
  have h₈ : 0 < e.D := by
    rcases e.dp.eq_or_lt with h|h
    · rw [←h] at h₅ ht; linarith
    exact h
  have h₉ : i ≠ 0 := by
    intro a
    rw [a,S.low] at h₅
    linarith
  apply (S.feasible i hi h₉).trans (test_mono V hm b _)
  unfold Reserve.fee
  rw [ha,hk,zero_mul,add_zero]
  apply le_of_lt
  field_simp
  linarith

lemma Schedule.sum (S : Schedule V H n b u W) :
    ∑ i ∈ Finset.range (n+1), (W i-W (i+1)) = 1 := by
  rw [sum_range_sub',S.full,S.empty,sub_zero]

def expected (s : ℝ) (e : Reserve) (b : Bool) (n : ℕ) (u W : ℕ → ℝ) (x : ℝ) :=
  (∑ i ∈ Finset.range (n+1), (W i-W (i+1))*area s (min (limit e x (u i)) 2.094)) +
    overlap b * area s 2.094 - (1+overlap b)*(max 0 (initial e x b))^2/2

theorem Schedule.bound (S : Schedule V H n b u W) (hm : Monotone H)
    (hp : e.p = shape) (ha : e.α = 0.30) (hk : e.κ = 0)
    (hs : s ∈ Icc (0:ℝ) 0.1276) (ok : 0 < s → regime.split)
    (hx : 0.1 ≤ limit e x 0) :
    expected s e b n u W x ≤ 1.094*(2*V.val Alphabet.full)^2*testPrice V (e.tests H) b x := by
  let T (i) := min (limit e x (u i)) 2.094
  let l := initial e x b
  have hl : l ≤ 0.1 := by unfold l; rw [initial_eq hp]; split; exact le_rfl; exact min_le_left _ _
  have ht : Monotone T := fun i j hij => min_le_min_right _ (by
    unfold limit
    linarith [mul_le_mul_of_nonneg_left (S.growing hij) e.dp])
  have h₀ : l ≤ T 0 := by unfold T; rw [S.low]; exact le_min (hl.trans hx) (by linarith)
  have h₁ : T n ≤ final e x b := by
    unfold T; rw [final_eq hp]
    split
    · exact min_le_right _ _
    apply min_le_min_right
    rcases S.high with hn|hn
    · rw [hn,top_limit]
    rw [hn,S.low]
    unfold limit; linarith [e.dp]
  apply le_trans _ (outlay V ((h₀.trans (ht (Nat.zero_le _))).trans h₁))
  apply le_trans _ (Stream.cumulative_sum _ _ ht h₀ h₁ S.empty
    (fun _ hi _ hz => S.price hm hp ha hk hi hz) (fun _ hz => full_price V hp x b hz))
  let c := (max 0 l)^2/2
  have he : (∑ i ∈ Finset.range (n+1), (W i-W (i+1)) * (area s (T i)-c)) ≤
      ∑ i ∈ Finset.range (n+1), (W i-W (i+1)) * (Plane.price V).pay l (T i) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (cumulative V hs ok hl (h₀.trans (ht (Nat.zero_le i))) (min_le_right _ _))
      (sub_nonneg.mpr (S.dec _ (Nat.le_of_lt_succ (mem_range.mp hi))))
  simp only [mul_sub,sum_sub_distrib,← sum_mul,S.sum,one_mul] at he
  have hh : overlap b * (area s 2.094-c) ≤ overlap b * (Plane.price V).pay l (final e x b) := by
    cases b
    · simp [overlap]
    rw [final_eq hp]
    simpa [overlap,c] using cumulative V hs ok hl (t := 2.094) (by linarith) le_rfl
  unfold expected
  change (∑ i ∈ Finset.range (n+1), (W i-W (i+1)) * area s (T i)) + overlap b * area s 2.094 -
    (1+overlap b)*(max 0 l)^2/2 ≤ _
  unfold c at he hh
  linarith only [he,hh]

end
end Shannon.Row.Plane
