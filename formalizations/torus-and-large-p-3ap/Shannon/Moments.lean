module

public import Shannon.PlaneCurve

@[expose] public section

/-!
# Suffix moments for a discrete distribution

Each record stores a tail mass and its first two moments, with
origin at the start of the tail. This permits a constant number of
integer operations for each truncated square, regardless of how many
layers it covers. The records are untrusted and checked by recurrence.
-/

namespace Shannon

def scan (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && scan p n

lemma scan_iff {p : ℕ → Bool} {n : ℕ} : scan p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,f⟩ i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h'
      · exact h
      exact f i h'
    exact fun h => ⟨h _ (by omega),fun i hi => h _ (by omega)⟩

namespace Row.Plane
open Finset

structure Ledger where
  n : ℕ
  data : ℕ

namespace Ledger

def line (T : Ledger) (i : ℕ) := Nat.shiftRight T.data (Nat.mul 128 i)
def w (T : Ledger) (i : ℕ) := Nat.land (T.line i) 1073741823
def a (T : Ledger) (i : ℕ) := Nat.land (Nat.shiftRight (T.line i) 30) 1099511627775
def b (T : Ledger) (i : ℕ) := Nat.land (Nat.shiftRight (T.line i) 70) 288230376151711743

def check (T : Ledger) := T.w 0 == 1000000000 && T.w (T.n+1) == 0 &&
  T.a (T.n+1) == 0 && T.b (T.n+1) == 0 &&
  scan (fun i => T.w (i+1) ≤ T.w i && T.w i ≤ 1000000000 &&
    T.a i == T.a (i+1) + T.w (i+1) &&
    T.b i == T.b (i+1) + 2*T.a (i+1) + T.w (i+1)) (T.n+1)

structure Valid (T : Ledger) : Prop where
  first : T.w 0 = 1000000000
  last : T.w (T.n+1) = 0
  last₁ : T.a (T.n+1) = 0
  last₂ : T.b (T.n+1) = 0
  row : ∀ i ≤ T.n, T.w (i+1) ≤ T.w i ∧ T.w i ≤ 1000000000 ∧
    T.a i = T.a (i+1) + T.w (i+1) ∧
    T.b i = T.b (i+1) + 2*T.a (i+1) + T.w (i+1)

variable {T : Ledger}

lemma valid (h : T.check = true) : T.Valid := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,scan_iff,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,f⟩ := h
  refine ⟨h₀,h₁,h₂,h₃,fun i hi => ?_⟩
  simpa only [and_assoc] using f i (Nat.lt_succ_of_le hi)

noncomputable section

def W (T : Ledger) (i : ℕ) : ℝ := T.w i / 1000000000

def tail (T : Ledger) (j : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range (T.n+1), if j ≤ i then ((T.w i:ℝ)-T.w (i+1))*f i else 0

lemma tail_end (T : Ledger) (f) : T.tail (T.n+1) f = 0 := by
  exact sum_eq_zero (fun _ h => ite_eq_right (not_le.mpr (mem_range.mp h)))

lemma tail_step (T : Ledger) {j} (hj : j ≤ T.n) (f) :
    T.tail j f = ((T.w j:ℝ)-T.w (j+1))*f j + T.tail (j+1) f := by
  have e : (∑ i ∈ range (T.n+1), if i=j then ((T.w i:ℝ)-T.w (i+1))*f i else 0) =
      ((T.w j:ℝ)-T.w (j+1))*f j := by rw [sum_ite_eq',ite_eq_left (mem_range.mpr (by omega))]
  unfold tail
  rw [← e,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | ring1 | omega

lemma Valid.values (h : T.Valid) {j} (hj : j ≤ T.n+1) (x d : ℝ) :
    T.tail j (fun i => x+d*i) = T.w j*(x+d*j) + T.a j*d ∧
    T.tail j (fun i => (x+d*i)^2) = T.w j*(x+d*j)^2 + 2*T.a j*(x+d*j)*d + T.b j*d^2 := by
  induction hj using Nat.decreasingInduction with
  | self => simp [tail_end,h.last,h.last₁,h.last₂]
  | of_succ j hj ih =>
    obtain ⟨_,_,ha,hb⟩ := h.row j (Nat.le_of_lt_succ hj)
    rw [tail_step _ (Nat.le_of_lt_succ hj),tail_step _ (Nat.le_of_lt_succ hj),ih.1,ih.2,ha,hb]
    push_cast
    constructor <;> ring

end

def cut (T : Ledger) (x k : ℕ) :=
  min (T.n+1) (Nat.div (Nat.add (Nat.sub k x) 210047) 210048)
def offset (x k j : ℕ) := Nat.sub (Nat.add x (Nat.mul 210048 j)) k

def linear (T : Ledger) (x k : ℕ) :=
  let j := T.cut x k
  Nat.add (Nat.mul (T.w j) (offset x k j)) (Nat.mul (T.a j) 210048)

def quad (T : Ledger) (x k : ℕ) :=
  let j := T.cut x k
  let u := offset x k j
  Nat.add (Nat.mul (T.w j) (Nat.mul u u))
    (Nat.add (Nat.mul (T.a j) (Nat.mul u 420096)) (Nat.mul (T.b j) 44120162304))

noncomputable section

def pos (x i : ℕ) : ℝ := ((x:ℝ)+210048*i)/1000000000
def point (k : ℕ) : ℝ := (k:ℝ)/1000000000

def mean (T : Ledger) (x : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ range (T.n+1), (T.W i-T.W (i+1))*f (pos x i)

lemma change (T : Ledger) (x k : ℕ) {f : ℝ → ℝ} (hf : f 0 = 0) :
    T.mean x (fun t => f (hinge (point k) t)) =
      T.tail (T.cut x k) (fun i => f ((x:ℝ)/1000000000-k/1000000000+0.000210048*i)) /
        1000000000 := by
  unfold mean tail
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro i hi
  have he : T.cut x k ≤ i ↔ k ≤ x+210048*i := by
    have := mem_range.mp hi
    change min (T.n+1) ((k-x+210047)/210048) ≤ i ↔ _
    omega
  simp only [he]
  split
  · rename_i h
    have hc : (k:ℝ) ≤ x+210048*(i:ℝ) := by exact_mod_cast h
    rw [hinge,point,pos,max_eq_right (by linarith)]
    rw [show ((x:ℝ)+210048*i)/1000000000 - k/1000000000 =
      (x:ℝ)/1000000000-k/1000000000+0.000210048*i by ring]
    unfold W; ring
  rename_i h
  have hc : (x:ℝ)+210048*i < k := by exact_mod_cast (not_le.mp h)
  rw [hinge,point,pos,max_eq_left (by linarith),hf,mul_zero,zero_div]

lemma Valid.eval (h : T.Valid) (x k : ℕ) :
    T.mean x (hinge (point k)) = T.linear x k / (1000000000000000000:ℝ) ∧
    T.mean x (square (point k)) = T.quad x k / (1000000000000000000000000000:ℝ) := by
  have h₁ := T.change x k (f := id) rfl
  have h₂ := T.change x k (f := (·^2)) (by norm_num)
  simp only [id_eq] at h₁
  unfold square
  rw [h₁,h₂]
  let j := T.cut x k
  have hj : j ≤ T.n+1 := min_le_left _ _
  have hv := h.values hj ((x:ℝ)/1000000000-k/1000000000) 0.000210048
  rw [hv.1,hv.2]
  unfold quad linear
  dsimp only
  change ((T.w j:ℝ)*_+T.a j*_)/_ = (↑(T.w j*offset x k j + T.a j*210048):ℝ)/_ ∧
    ((T.w j:ℝ)*_+_+_)/_ =
      (↑(T.w j*(offset x k j*offset x k j) +
        (T.a j*(offset x k j*420096)+T.b j*44120162304)):ℝ)/_
  rcases hj.eq_or_lt with hj|hj
  · rw [hj,h.last,h.last₁,h.last₂]; norm_num
  have hs : k ≤ x+210048*j := by
    change min (T.n+1) ((k-x+210047)/210048) < T.n+1 at hj
    change k ≤ x+210048*min (T.n+1) ((k-x+210047)/210048)
    omega
  change k ≤ x+210048*j at hs
  dsimp only [offset]
  change _ = (↑(T.w j*(x+210048*j-k) + T.a j*210048):ℝ)/_ ∧
    _ = (↑(T.w j*((x+210048*j-k)*(x+210048*j-k)) +
        (T.a j*((x+210048*j-k)*420096)+T.b j*44120162304)):ℝ)/_
  push_cast [Nat.cast_sub hs]
  constructor <;> ring

end
end Ledger
end Row.Plane
end Shannon
