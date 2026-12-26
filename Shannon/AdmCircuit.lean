module

public import Shannon.Logarithm

@[expose] public section

/-!
# Directed arithmetic for sums of positive monomials

Each gate stores an integer mass and an affine upper bound for the loss
in its base-two logarithm. Coordinate zero pays for constants. All other
coordinates are nonnegative costs (negative logarithms of the inputs).
A zero mass needs no logarithmic estimate.
-/
namespace Shannon.AdmCircuit
open Logarithm

abbrev Vec := List ℤ
abbrev D := Logarithm.scale
theorem dpos : 0 < D := by unfold D scale; positivity
theorem dr : (0:ℝ) < D := by exact_mod_cast dpos

def plus : Vec → Vec → Vec
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b) :: plus as bs

def times (m : ℕ) (a : Vec) := a.map (fun k => (m:ℤ)*k)
def up (m : ℕ) (a : Vec) := a.map (fun k => -((-k)/(m:ℤ)))

noncomputable def cost (x : ℕ → ℝ) : Vec → ℝ
  | [] => 0
  | a::as => a * x 0 + cost (fun i => x (i+1)) as

variable (x : ℕ → ℝ)
@[simp] theorem cost_plus (a b : Vec) : cost x (plus a b) = cost x a + cost x b := by
  induction a generalizing x b with
  | nil => simp [cost,plus]
  | cons a l ih =>
    cases b with
    | nil => simp [cost,plus]
    | cons b r => simp only [plus,cost,Int.cast_add,ih]; ring

@[simp] theorem cost_times (m : ℕ) (a : Vec) : cost x (times m a) = m * cost x a := by
  induction a generalizing x with
  | nil => simp [cost,times]
  | cons a l ih =>
    change cost x ((m:ℤ)*a :: times m l) = _
    rw [cost,cost,ih]
    push_cast
    ring

theorem cost_up (hx : ∀ i, 0 ≤ x i) {m : ℕ} (hm : 0 < m) (a : Vec) :
    cost x a ≤ m * cost x (up m a) := by
  induction a generalizing x with
  | nil => simp [cost,up]
  | cons a l ih =>
    change cost x (a::l) ≤ (m:ℝ) * cost x (-((-a)/(m:ℤ)) :: up m l)
    rw [cost,cost,mul_add,← mul_assoc]
    apply add_le_add _ (ih _ (fun i => hx _))
    apply mul_le_mul_of_nonneg_right _ (hx _)
    have h : a ≤ (m:ℤ) * -((-a)/(m:ℤ)) := by
      have := Int.ediv_mul_le (-a) (by omega : (m:ℤ) ≠ 0)
      linarith
    exact_mod_cast h

structure Term where
  m : ℕ
  g : Vec

noncomputable def mass (m : ℕ) : ℝ := (m:ℝ) / D

lemma mass_pos {m : ℕ} (hm : 0 < m) : 0 < mass m := div_pos (by positivity) dr

def Valid (t : Term) (r : ℝ) : Prop :=
  0 ≤ r ∧ (0 < t.m → 0 < r ∧
    rightBound (mass t.m) ≤ rightBound r + cost x t.g / D)

def prod (t u : Term) : Term := ⟨t.m * u.m / D, plus t.g u.g⟩
def add (t u : Term) : Term :=
  if t.m = 0 then u else if u.m = 0 then t else
    ⟨t.m+u.m, up (t.m+u.m) (plus (times t.m t.g) (times u.m u.g))⟩

lemma mono {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : rightBound a ≤ rightBound b :=
  div_le_div_of_nonneg_right (Real.log_le_log ha h) (Real.log_pos (by norm_num)).le

lemma log_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    rightBound (a*b) = rightBound a + rightBound b := by
  rw [rightBound,rightBound,rightBound,Real.log_mul ha.ne' hb.ne',add_div]

variable {x} {t u : Term} {r s : ℝ}

lemma Valid.weaken (h : Valid x t r) (hrs : r ≤ s) : Valid x t s := by
  refine ⟨h.1.trans hrs, fun hm => ?_⟩
  obtain ⟨hp,hl⟩ := h.2 hm
  exact ⟨hp.trans_le hrs,hl.trans (add_le_add_left (mono hp hrs) _)⟩

lemma Valid.prod (h : Valid x t r) (k : Valid x u s) :
    Valid x (prod t u) (r * s) := by
  refine ⟨mul_nonneg h.1 k.1, fun hm => ?_⟩
  change 0 < t.m * u.m / D at hm
  have ht : 0 < t.m := Nat.pos_of_ne_zero (by intro he; simp [he] at hm)
  have hu : 0 < u.m := Nat.pos_of_ne_zero (by intro he; simp [he] at hm)
  obtain ⟨hr,hl⟩ := h.2 ht
  obtain ⟨hs,hk⟩ := k.2 hu
  have hv : mass (t.m * u.m / D) ≤ mass t.m * mass u.m := by
    have hd := dr
    unfold mass
    field_simp
    exact_mod_cast Nat.div_mul_le_self (t.m*u.m) D
  refine ⟨mul_pos hr hs, (mono (mass_pos hm) hv).trans ?_⟩
  simp only [AdmCircuit.prod,cost_plus,log_mul (mass_pos ht) (mass_pos hu),
    log_mul hr hs,add_div]
  linarith


lemma tangent {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    a * (rightBound b - rightBound a + rightBound p - rightBound q) * Real.log 2 ≤
    b * p / q - a := by
  have h := Real.log_le_sub_one_of_pos (show 0 < b*p/(a*q) by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul hb.ne' hp.ne',
    Real.log_mul ha.ne' hq.ne'] at h
  unfold rightBound
  rw [← sub_div,← add_div,← sub_div,mul_assoc,div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  have h' := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_sub,mul_sub,mul_div_assoc', mul_div_mul_left _ _ ha.ne'] at h'
  linarith

lemma merge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hs : 0 < s) :
    (a+b) * (rightBound (a+b) - rightBound (r+s)) ≤
    a * (rightBound a - rightBound r) + b * (rightBound b - rightBound s) := by
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ)<2))
  have h := add_le_add (tangent ha (add_pos ha hb) hr (add_pos hr hs))
    (tangent hb (add_pos ha hb) hs (add_pos hr hs))
  have he : (a+b)*r/(r+s) + (a+b)*s/(r+s) = a+b := by
    rw [← add_div,← mul_add,mul_div_cancel_right₀ _ (by positivity)]
  linarith only [h,he]

lemma Valid.add (hx : ∀ i, 0 ≤ x i) (h : Valid x t r) (k : Valid x u s) :
    Valid x (add t u) (r+s) := by
  unfold AdmCircuit.add
  split
  · exact k.weaken (le_add_of_nonneg_left h.1)
  split
  · exact h.weaken (le_add_of_nonneg_right k.1)
  next ht hu =>
    replace ht := Nat.pos_of_ne_zero ht
    replace hu := Nat.pos_of_ne_zero hu
    obtain ⟨hr,hl⟩ := h.2 ht
    obtain ⟨hs,hk⟩ := k.2 hu
    refine ⟨(add_pos hr hs).le,fun _ => ⟨add_pos hr hs,?_⟩⟩
    dsimp only
    have hm := merge (mass_pos ht) (mass_pos hu) hr hs
    rw [show mass t.m + mass u.m = mass (t.m+u.m) by simp [mass,add_div]] at hm
    have hb := cost_up x hx (add_pos ht hu) (plus (times t.m t.g) (times u.m u.g))
    rw [cost_plus,cost_times,cost_times,Nat.cast_add] at hb
    have h1 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hl) (mass_pos ht).le
    have h2 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hk) (mass_pos hu).le
    rw [← sub_le_iff_le_add']
    apply le_of_mul_le_mul_left _ (mass_pos (add_pos ht hu))
    refine hm.trans ((add_le_add h1 h2).trans ?_)
    unfold mass
    rw [Nat.cast_add]
    have hd := dr
    field_simp
    exact hb


def singleton : ℕ → ℤ → Vec
  | 0, a => [a]
  | i+1, a => 0 :: singleton i a

@[simp] lemma cost_single (x : ℕ → ℝ) (i : ℕ) (a : ℤ) :
    cost x (singleton i a) = a * x i := by
  induction i generalizing x with
  | zero => simp [singleton,cost]
  | succ i ih => simp [singleton,cost,ih]

def leaf (m i : ℕ) (neg : Bool) : Term :=
  ⟨m, -logLower D m :: singleton i (if neg then -(D:ℤ) else (D:ℤ))⟩

noncomputable def costs (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => -rightBound (y i)

lemma nn {y : ℕ → ℝ} (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1) : ∀ i, 0 ≤ costs y i := by
  rintro (_|i)
  · exact zero_le_one
  · simpa [costs,rightBound] using mono (hy i).1 (hy i).2

def lit (m : ℕ) : Term := ⟨m,[]⟩
lemma literal (m : ℕ) : Valid x (lit m) (mass m) := by
  have hd := dr
  exact ⟨by unfold mass; positivity,fun hm => ⟨mass_pos hm, by simp [lit,cost]⟩⟩

lemma input {y : ℕ → ℝ} (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1)
    (m i : ℕ) (neg : Bool) :
    Valid (costs y) (leaf m i neg) (if neg then (y i)⁻¹ else y i) := by
  have hp := (hy i).1
  have hd := dr
  have hv : 0 < (if neg then (y i)⁻¹ else y i) := by split <;> positivity
  refine ⟨hv.le,fun hm => ⟨hv,?_⟩⟩
  change 0 < m at hm
  have hl := log_lower dpos hm
  rw [show (D:ℝ)/m = (mass m)⁻¹ by simp [mass],rightBound, Real.log_inv, neg_div,
    ← rightBound] at hl
  simp only [leaf,cost,Int.cast_neg,cost_single,costs]
  change (logLower D m : ℝ) / D ≤ _ at hl
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte,Int.cast_neg,Int.cast_natCast]
  · rw [mul_one,add_div,neg_div,mul_div_cancel_left₀ _ hd.ne']
    linarith
  · rw [show rightBound (y i)⁻¹ = -rightBound (y i) by simp [rightBound,neg_div],
      mul_one,add_div,neg_div,neg_mul,neg_div,mul_div_cancel_left₀ _ hd.ne']
    linarith

/-- Each test bounds a circuit output by one. The ledger accumulates
the resulting lower bounds, with an independent nonnegative weight. -/
def bill (t : Term) (w : ℕ) : Vec :=
  if t.m = 0 then [] else times w (plus [-logLower t.m D] t.g)

lemma payable {y : ℕ → ℝ} (h : Valid (costs y) t r) (hr : r ≤ 1) (w : ℕ) :
    0 ≤ cost (costs y) (bill t w) := by
  unfold bill
  split
  · simp [cost]
  next hm =>
    have hp := Nat.pos_of_ne_zero hm
    obtain ⟨hr',hl⟩ := h.2 hp
    have h0 := mono hr' hr
    rw [show rightBound 1 = 0 by simp [rightBound]] at h0
    have hb := log_lower hp dpos
    change _ ≤ rightBound (mass t.m) at hb
    have hc := (div_le_div_iff_of_pos_right dr).mp
      (hb.trans (hl.trans (add_le_of_nonpos_left h0)))
    rw [cost_times,cost_plus,cost,cost]
    apply mul_nonneg (by positivity)
    simp only [Int.cast_neg,costs,mul_one,add_zero]
    linarith


inductive Gate
  | const (m : ℕ)
  | inp (m i : ℕ) (inv : Bool)
  | mul (i j : ℕ)
  | sum (i j : ℕ)
  | test (i w : ℕ)

structure State where
  data : Array Term := #[]
  acc : Vec := []

def State.read (a : State) (i : ℕ) := a.data[i]?.getD (lit 0)
noncomputable def read (v : Array ℝ) (i : ℕ) := v[i]?.getD 0

def gate (a : State) : Gate → Term
  | .const m => lit m
  | .inp m i neg => leaf m i neg
  | .mul i j => prod (a.read i) (a.read j)
  | .sum i j => add (a.read i) (a.read j)
  | .test _ _ => lit 0

noncomputable def realGate (y : ℕ → ℝ) (v : Array ℝ) : Gate → ℝ
  | .const m => mass m
  | .inp _ i neg => if neg then (y i)⁻¹ else y i
  | .mul i j => read v i * read v j
  | .sum i j => read v i + read v j
  | .test _ _ => 0

def payment (a : State) : Gate → Vec
  | .test i w => bill (a.read i) w
  | _ => []

def step (a : State) (g : Gate) : State :=
  ⟨a.data.push (gate a g), plus (payment a g) a.acc⟩

def allowed (v : Array ℝ) : Gate → Prop
  | .test i _ => read v i ≤ 1
  | _ => True

def Tests (y : ℕ → ℝ) (v : Array ℝ) : List Gate → Prop
  | [] => True
  | g::gs => allowed v g ∧ Tests y (v.push (realGate y v g)) gs


lemma sound {y : ℕ → ℝ} (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1)
    {gs : List Gate} {v : Array ℝ} {a : State} (ok : Tests y v gs)
    (hs : a.data.size = v.size)
    (hv : ∀ i, Valid (costs y) (a.read i) (read v i))
    (ha : 0 ≤ cost (costs y) a.acc) :
    0 ≤ cost (costs y) (gs.foldl step a).acc := by
  induction gs generalizing a v with
  | nil => exact ha
  | cons g gs ih =>
    obtain ⟨hh,ht⟩ := ok
    have hg : Valid (costs y) (gate a g) (realGate y v g) := by
      cases g with
      | const m => exact literal m
      | inp m i neg => exact input hy m i neg
      | mul i j => exact (hv i).prod (hv j)
      | sum i j => exact Valid.add (nn hy) (hv i) (hv j)
      | test i w => simpa [mass,gate,realGate] using (literal (x := costs y) 0)
    rw [List.foldl_cons]
    apply ih ht
    · simp [step,hs]
    · intro i
      have h := hv i
      unfold State.read read at h
      simp only [step, State.read,read,Array.getElem?_push,hs]
      split
      · exact hg
      · exact h
    · rw [step,cost_plus]
      apply add_nonneg _ ha
      cases g with
      | test i w => exact payable (hv i) hh w
      | _ => simp [payment,cost]


def worst : List (ℕ × ℕ) → Vec → ℤ
  | (n,d)::bs, a::as => max a 0 * (-logLower n d) + worst bs as
  | _, _ => 0

def exceeds (acc : Vec) (bounds : List (ℕ × ℕ)) : Bool :=
  match acc with
  | [] => false
  | a::as => decide (as.length ≤ bounds.length ∧
      bounds.all (fun p => decide (0 < p.1 ∧ 0 < p.2)) ∧
      a * (D:ℤ) + worst bounds as < 0)

lemma penalty {y : ℕ → ℝ} (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1)
    {bounds : List (ℕ × ℕ)} {z : Vec}
    (hfloor : ∀ (i n d : ℕ), bounds[i]? = some (n,d) → (n:ℝ)/d ≤ y i)
    (hp : ∀ p ∈ bounds, 0 < p.1 ∧ 0 < p.2) (hlen : z.length ≤ bounds.length) :
    cost (fun i => -rightBound (y i)) z * D ≤ (worst bounds z : ℝ) := by
  induction z generalizing bounds y with
  | nil => cases bounds <;> simp [cost,worst]
  | cons a l ih =>
    cases bounds with
    | nil => simp at hlen
    | cons p bs =>
      obtain ⟨n,d⟩ := p
      obtain ⟨hn,hd⟩ := hp _ List.mem_cons_self
      have h := (log_lower hn hd).trans (mono (by positivity) (hfloor 0 n d rfl))
      have h1 := (div_le_iff₀ dr).mp h
      have h0 : 0 ≤ -rightBound (y 0) := nn hy 1
      have h2 := ih (y := fun i => y (i+1)) (bounds := bs) (fun i => hy _)
        (fun i n d h => hfloor (i+1) n d (by simpa using h))
        (fun q h => hp q (List.mem_cons_of_mem _ h)) (by simpa using hlen)
      rw [cost,add_mul,worst,Int.cast_add,Int.cast_mul,Int.cast_neg]
      apply add_le_add _ h2
      rw [mul_assoc]
      have h3 : -rightBound (y 0) * D ≤ -(logLower n d:ℝ) := by linarith
      exact mul_le_mul (by exact_mod_cast le_max_left a 0) h3
        (mul_nonneg h0 dr.le) (by exact_mod_cast le_max_right a 0)

theorem cost_contradiction (acc : Vec) (bounds : List (ℕ × ℕ))
    (checked : exceeds acc bounds = true) {y : ℕ → ℝ}
    (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1)
    (hfloor : ∀ (i n d : ℕ), bounds[i]? = some (n,d) → (n:ℝ)/d ≤ y i)
    (h : 0 ≤ cost (costs y) acc) : False := by
  cases acc with
  | nil => contradiction
  | cons a l =>
    unfold exceeds at checked
    dsimp only at checked
    simp only [decide_eq_true_eq,List.all_eq_true] at checked
    obtain ⟨hl,hp,hc⟩ := checked
    have he' : (a:ℝ) * D + (worst bounds l:ℝ) < 0 := by exact_mod_cast hc
    rw [cost] at h
    simp only [costs,mul_one] at h
    have h' := penalty hy hfloor hp hl
    linarith only [he',h',mul_nonneg h dr.le]

def passes (gs : List Gate) (bounds : List (ℕ × ℕ)) :=
  exceeds (gs.foldl step {}).acc bounds

/-- A passing arithmetic certificate rules out all inputs in the stated box
satisfying the real circuit tests. The real tests do not refer to the
integer anchor masses, logarithm approximations or multipliers. -/
theorem contradiction (gs : List Gate) (bounds : List (ℕ × ℕ))
    (checked : passes gs bounds = true) {y : ℕ → ℝ}
    (hy : ∀ i, y i ∈ Set.Ioc (0:ℝ) 1)
    (hfloor : ∀ (i n d : ℕ), bounds[i]? = some (n,d) → (n:ℝ)/d ≤ y i)
    (ht : Tests y #[] gs) : False := by
  apply cost_contradiction _ _ checked hy hfloor
  exact sound (a := {}) hy ht rfl (by
    intro i
    simpa [State.read,read,mass] using (literal (x := costs y) 0)) le_rfl

def decode (s : String) : Gate :=
  match (s.splitOn " ").map (fun t => t.toNat?.getD 0) with
  | [1,m,i,b] => .inp m i (b == 1)
  | [2,i,j] => .mul i j
  | [3,i,j] => .sum i j
  | [4,i,w] => .test i w
  | [0,m] => .const m
  | _ => .const 0

def parse (s : String) := (s.splitOn "\n").map decode
end Shannon.AdmCircuit

