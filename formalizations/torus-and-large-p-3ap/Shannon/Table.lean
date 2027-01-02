module

public import Shannon.SplineArea

@[expose] public section

/-!
# Certificates for linear splines

The first column gives the knot values in billionths. The remaining
columns cache the first four primitives. An endpoint beyond the
last knot uses the last record with zero slope.
-/

namespace Shannon

structure Table where
  n : ℕ
  pos : 0 < n
  values : ℕ
  first : ℕ
  second : ℕ
  third : ℕ
  fourth : ℕ

namespace Table

def get (data stride mask i : ℕ) := Nat.land (Nat.shiftRight data (Nat.mul stride i)) mask
def w (T : Table) := get T.values 32 4294967295
def a (T : Table) := get T.first 48 281474976710655
def b (T : Table) := get T.second 64 18446744073709551615
def c (T : Table) := get T.third 80 1208925819614629174706175
def d (T : Table) := get T.fourth 96 79228162514264337593543950335
def gap (T : Table) (i : ℕ) :=
  if i < T.n then Nat.sub (T.w (Nat.add i 1)) (T.w i) else 0

def record (T : Table) (i : ℕ) :=
  let y := T.w i
  let r := T.gap i
  T.w i ≤ T.w (i+1) &&
  T.a (i+1) == T.a i + 2*y + r &&
  T.b (i+1) == T.b i + 3*T.a i + 3*y + r &&
  T.c (i+1) == T.c i + 4*T.b i + 6*T.a i + 4*y + r &&
  T.d (i+1) == T.d i + 5*T.c i + 10*T.b i + 10*T.a i + 5*y + r

def check (T : Table) := T.a 0 == 0 && T.b 0 == 0 && T.c 0 == 0 && T.d 0 == 0 &&
  scan T.record T.n

/-- M and K are given in thousandths. -/
def control (T : Table) (M K : ℕ) := scan (fun i =>
  T.gap i * T.n ≤ M * 1000000 && (T.gap (i+1) - T.gap i) * (T.n*T.n) ≤ K * 2000000) T.n

def pack (n : ℕ) (v : ℕ → ℕ) (stride : ℕ) :=
  (List.range (n+1)).foldl (fun x i => x + (v i <<< (stride*i))) 0

/-- Candidate cache, with no trust placed in its computation. -/
def generate (n : ℕ) (hn : 0 < n) (values : ℕ) : Table :=
  let v := get values 32 4294967295
  let step (t : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) :=
    let (a,b,c,d) := t.1
    let (A,B,C,D) := t.2
    let y := v i
    let r := v (i+1)-y
    ((a+2*y+r, b+3*a+3*y+r, c+4*b+6*a+4*y+r, d+5*c+10*b+10*a+5*y+r),
      (A+(a <<< (48*i)), B+(b <<< (64*i)), C+(c <<< (80*i)), D+(d <<< (96*i))))
  let (A,B,C,D) := ((List.range (n+1)).foldl step ((0,0,0,0),(0,0,0,0))).2
  ⟨n,hn,values,A,B,C,D⟩

/-- Assemble candidate columns for use with `eval%`. -/
def data (n : ℕ) (hn : 0 < n) (v : ℕ → ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let T := generate n hn (pack n v 32)
  (T.values,T.first,T.second,T.third,T.fourth)

def ofData (n : ℕ) (hn : 0 < n) (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Table :=
  ⟨n,hn,t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2⟩

noncomputable section

def num (z : ℕ) := (z:ℝ)/1000000000
def spline (T : Table) : Spline := ⟨T.n,T.pos,fun i => num (T.w i)⟩

structure Valid (T : Table) : Prop where
  inc : T.spline.Increasing
  one : ∀ i ≤ T.n, T.spline.cum 1 i = num (T.a i)
  two : ∀ i ≤ T.n, T.spline.cum 2 i = num (T.b i)
  three : ∀ i ≤ T.n, T.spline.cum 3 i = num (T.c i)
  four : ∀ i ≤ T.n, T.spline.cum 4 i = num (T.d i)

variable {T : Table}

lemma diff_eq (T : Table) (i : ℕ) (h : i < T.n → T.w i ≤ T.w (i+1)) :
    T.spline.diff i = num (T.gap i) := by
  unfold Spline.diff gap
  rw [show T.spline.n = T.n by rfl]
  by_cases hi : i < T.n
  · rw [ite_eq_left hi,ite_eq_left hi,Spline.rise]
    change num (T.w (i+1)) - num (T.w i) = num (T.w (i+1)-T.w i)
    unfold num; rw [Nat.cast_sub (h hi)]; ring
  rw [ite_eq_right hi,ite_eq_right hi]; simp [num]

lemma valid (h : T.check = true) : T.Valid := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,scan_iff,record,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,hr⟩ := h
  have inc : T.spline.Increasing := by
    intro i hi
    have hm := (hr i hi).1.1.1.1
    change 0 ≤ num (T.w (i+1))-num (T.w i)
    unfold num
    rw [sub_nonneg]; gcongr
  have all (i) (hi : i ≤ T.n) :
      T.spline.cum 1 i = num (T.a i) ∧ T.spline.cum 2 i = num (T.b i) ∧
      T.spline.cum 3 i = num (T.c i) ∧ T.spline.cum 4 i = num (T.d i) := by
    induction i with
    | zero => simp [Spline.cum_first,h₀,h₁,h₂,h₃,num]
    | succ i ih =>
      obtain ⟨⟨⟨⟨hm,ha⟩,hb⟩,hc⟩,hd⟩ := hr i hi
      obtain ⟨a,b,c,d⟩ := ih (by omega)
      have hu : T.spline.within i 1 := ⟨zero_le_one,.inl le_rfl⟩
      have e₁ := T.spline.local1 (Nat.le_of_succ_le hi) hu
      have e₂ := T.spline.local2 (Nat.le_of_succ_le hi) hu
      have e₃ := T.spline.local3 (Nat.le_of_succ_le hi) hu
      have e₄ := T.spline.local4 (Nat.le_of_succ_le hi) hu
      simp only [a,b,c,d,show T.spline.v i = num (T.w i) by rfl,
        T.diff_eq i (fun _ => hm)] at e₁ e₂ e₃ e₄
      simp only [Spline.cum,← T.spline.loc_step,e₁,e₂,e₃,e₄,ha,hb,hc,hd]
      unfold num
      push_cast
      exact ⟨by ring,by ring,by ring,by ring⟩
  exact ⟨inc,fun i hi => (all i hi).1,fun i hi => (all i hi).2.1,
    fun i hi => (all i hi).2.2.1,fun i hi => (all i hi).2.2.2⟩

lemma Valid.diff (h : T.Valid) (i) : T.spline.diff i = num (T.gap i) := by
  apply T.diff_eq
  intro hi
  have hm := sub_nonneg.mp (h.inc i hi)
  change (T.w i:ℝ)/1000000000 ≤ (T.w (i+1):ℝ)/1000000000 at hm
  exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right (by norm_num)).mp hm)

lemma Valid.rise (h : T.Valid) {i} (hi : i < T.n) :
    T.spline.rise i = num (T.gap i) := by rw [← h.diff,Spline.diff,ite_eq_left (show i < T.spline.n from hi)]

lemma Valid.controlled (h : T.Valid) {m k : ℕ} (hc : T.control m k = true) :
    T.spline.Steepness (m/1000) ∧ T.spline.Curvature (k/1000) := by
  simp only [control,scan_iff,Bool.and_eq_true,decide_eq_true_eq] at hc
  constructor
  · intro i hi
    have he : (T.gap i:ℝ)*T.n ≤ m*1000000 := by exact_mod_cast (hc i hi).1
    rw [h.rise hi,num]
    change _ * (T.n:ℝ) ≤ _
    linarith
  intro i hi
  have hi' : i < T.n := Nat.lt_of_succ_lt hi
  have he : (T.gap (i+1):ℝ)*(T.n*T.n) ≤ k*2000000+T.gap i*(T.n*T.n) := by
    have hl := (hc i hi').2
    have hm := Nat.mul_le_mul_right (T.n*T.n) (show T.gap (i+1) ≤
      T.gap (i+1)-T.gap i+T.gap i by omega)
    rw [Nat.add_mul] at hm
    exact_mod_cast hm.trans (Nat.add_le_add_right hl _)
  rw [h.rise hi,h.rise hi',num,num]
  change _ * (T.n:ℝ)^2 ≤ _
  linarith

end
end Table
end Shannon
