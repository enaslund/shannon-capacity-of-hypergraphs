module

public import Shannon.Sheets
public import Shannon.Mesh

@[expose] public section

/-!
# Ordered blocks in three intervals modulo 101

Read the first letter in decreasing order. The remaining two belong
to an interval which can have a different length. At each boundary
of the first interval a test can discard a block, retain an entire
suffix, or use a further score to choose the last letters.
-/

namespace Shannon.Example
open Graph Finset

abbrev I (a : ℕ) := segment 101 (51+a)
abbrev Letter (a : ℕ) := Fin (51+a)

variable {a b : ℕ}

def twice (x : Letter b) :=
  if x.val < b then 101+2*x.val-2*b else 2*(x.val-b)

def legal (hi : Bool) (x : Letter b) :=
  if hi then x.val < b ∨ 2*b ≤ x.val else b ≤ x.val

instance (h) (x : Letter b) : Decidable (legal h x) := by
  unfold legal; split <;> infer_instance

lemma residue (hb : b ≤ 25) {x y z : Letter b} (e : (I b).H x y z) :
    x.val+z.val = 2*y.val ∨ x.val+z.val+101 = 2*y.val ∨ x.val+z.val = 2*y.val+101 := by
  have h := congrArg ZMod.val (show (x.val:ZMod 101)+z.val = y.val+y.val from e)
  rw [← Nat.cast_add,← Nat.cast_add,ZMod.val_natCast,ZMod.val_natCast] at h
  have hx : (x.val+z.val)/101=0 ∨ (x.val+z.val)/101=1 := by omega
  have hy : (y.val+y.val)/101=0 ∨ (y.val+y.val)/101=1 := by omega
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> omega

def marked (h : Bool) (x : Letter b) := if h then -(twice x : ℝ) else (twice x : ℝ)

lemma marks (hb : b ≤ 25) {h x y z} (hx : legal h x) (hy : legal h y) (hz : legal h z)
    (he : (I b).H x y z) :
    marked h x < marked h y ∨ marked h z < marked h y ∨ (x=y ∧ y=z) := by
  have hr := residue hb he
  suffices (if h then twice y < twice x else twice x < twice y) ∨
      (if h then twice y < twice z else twice z < twice y) ∨
      (x.val=y.val ∧ y.val=z.val) by
    cases h <;> simpa [marked,Fin.ext_iff] using this
  cases h <;> simp only [legal,twice,ite_true,Bool.false_eq_true,ite_false] at * <;>
    split_ifs <;> omega

lemma mixed (hb : b ≤ 25) {x y z} (hx : legal false x) (hz : legal false z)
    (he : (I b).H x y z) : twice x + twice z = 2*twice y := by
  have h := residue hb he
  change b ≤ x.val at hx
  change b ≤ z.val at hz
  unfold twice
  split_ifs <;> omega

def high (i : Letter a) := decide (51 ≤ i.val)
def center (i : Letter a) := 2*a ≤ i.val ∧ i.val ≤ 50
instance (i : Letter a) : Decidable (center i) := by unfold center; infer_instance

/-- The two scores are functions of the doubled residue. -/
structure Rule where
  d : ℤ
  p : ℤ
  L : ℤ
  c : ℕ
  r : ℤ
  first : ℕ → ℤ
  last : ℕ → ℤ

def ConvexScore (s : ℕ → ℤ) :=
  ∀ x y z, x+z = 2*y → 2*s y ≤ s x+s z

namespace Rule
variable (R : Rule)

def budget (i : Letter a) (x : Letter b) : ℤ :=
  R.d + R.p * (if high i then (↑(i.val-51:ℕ):ℤ) else 2*(↑(i.val/2:ℕ):ℤ)) - R.first (twice x)

def allowed (i : Letter a) (x : Letter b) :=
  legal (high i) x ∧ (if high i then 2*R.budget i x ≤ R.L else 0 ≤ R.budget i x)

def stop (i : Letter a) (x : Letter b) :=
  if high i then R.budget i x < 0 else R.L < R.budget i x

def take (i : Letter a) (x t : Letter b) :=
  legal (high i) t ∧ (if high i then R.r + R.c * R.budget i x < R.last (twice t)
    else R.last (twice t) ≤ R.r + R.c * R.budget i x)

instance (i : Letter a) (x : Letter b) : Decidable (R.allowed i x) := by
  unfold allowed; split <;> infer_instance

instance (i : Letter a) (x : Letter b) : Decidable (R.stop i x) := by
  unfold stop; split <;> infer_instance

instance (i : Letter a) (x t : Letter b) : Decidable (R.take i x t) := by
  unfold take; split <;> infer_instance

def tailSet (i : Letter a) (x : Letter b) : Set (Letter b) :=
  if R.allowed i x then if R.stop i x then Set.univ else {t | R.take i x t} else ∅

def column (b : ℕ) (i : Letter a) : Set (I b ⊠ I b) :=
  if center i then Set.univ else {w | w.2 ∈ R.tailSet i w.1}

lemma low {i : Letter a} {x t} (hi : i.val < 2*a) (ha : a ≤ 25) (h : (x,t) ∈ R.column b i) :
    legal false x ∧ 0 ≤ R.budget i x ∧
    (R.budget i x ≤ R.L → legal false t ∧ R.last (twice t) ≤ R.r + R.c * R.budget i x) := by
  have hc : ¬center i := by unfold center; omega
  have e : high i = false := by simp [high]; omega
  rw [column,ite_eq_right hc] at h
  change t ∈ R.tailSet i x at h
  unfold tailSet at h
  split at h
  · rename_i hx
    simp only [allowed,e,Bool.false_eq_true,ite_false] at hx
    refine ⟨hx.1,hx.2,fun hl => ?_⟩
    simp [stop,e,not_lt.mpr hl,take] at h
    exact h
  contradiction

lemma upper {j : Letter a} {y u} (hj : 51 ≤ j.val) (h : (y,u) ∈ R.column b j) :
    2*R.budget j y ≤ R.L ∧
    (0 ≤ R.budget j y → R.r + R.c * R.budget j y < R.last (twice u)) := by
  have hc : ¬center j := by unfold center; omega
  have e : high j = true := by simp [high,hj]
  rw [column,ite_eq_right hc] at h
  change u ∈ R.tailSet j y at h
  unfold tailSet at h
  split at h
  · rename_i hy
    simp only [allowed,e,ite_true] at hy
    refine ⟨hy.2,fun hl => ?_⟩
    simp [stop,e,not_lt.mpr hl,take] at h
    exact h.2
  contradiction

lemma outer (ha : a ≤ 25) (hb : b ≤ 25) (hf : ConvexScore R.first) (hg : ConvexScore R.last)
    {i j k : Letter a} {x y z t u v} (hx : (x,t) ∈ R.column b i)
    (hy : (y,u) ∈ R.column b j) (hz : (z,v) ∈ R.column b k)
    (h : (I a).H i j k) (hs : (I b).H x y z) (ht : (I b).H t u v) :
    j.val < i.val ∨ j.val < k.val ∨ (i=j ∧ j=k) := by
  have e := residue ha h
  suffices j.val < i.val ∨ j.val < k.val ∨ (i.val=j.val ∧ j.val=k.val) from
    this.imp_right (Or.imp_right fun ⟨a,b⟩ => ⟨Fin.ext a, Fin.ext b⟩)
  by_contra! hn
  have hi : i.val < 2*a := by omega
  have hk : k.val < 2*a := by omega
  have hj : 51 ≤ j.val := by omega
  obtain ⟨h₁,h₂,h₃⟩ := R.low hi ha hx
  obtain ⟨h₄,h₅,h₆⟩ := R.low hk ha hz
  obtain ⟨h₇,h₈⟩ := R.upper hj hy
  have h₉ : R.budget i x + R.budget k z ≤ 2*R.budget j y := by
    have h' : (i.val/2:ℕ) + (k.val/2:ℕ) = j.val-51 := by omega
    have h'' : (↑(i.val/2:ℕ):ℤ) + ↑(k.val/2:ℕ) = ↑(j.val-51:ℕ) := by exact_mod_cast h'
    simp only [budget,high,decide_eq_true_eq,show ¬51 ≤ i.val by omega,
      show ¬51 ≤ k.val by omega,hj,ite_true,ite_false]
    linarith only [congrArg (R.p * ·) h'',hf _ _ _ (mixed hb h₁ h₄ hs)]
  obtain ⟨hx',ht'⟩ := h₃ (by omega)
  obtain ⟨hz',hv'⟩ := h₆ (by omega)
  linarith only [hg _ _ _ (mixed hb hx' hz' ht),ht',hv',h₈ (by omega),
    mul_le_mul_of_nonneg_left h₉ (Int.natCast_nonneg R.c)]

def free (i : Letter a) (x : Letter b) : ℕ :=
  if R.allowed i x ∧ R.stop i x then 1 else 0

def count (i : Letter a) (x : Letter b) : ℕ :=
  if R.allowed i x ∧ ¬R.stop i x then ∑ t : Letter b, if R.take i x t then 1 else 0 else 0

def c₂ (i : Letter a) : ℕ := if center i then 1 else 0
def c₁ (b : ℕ) (i : Letter a) : ℕ := if center i then 0 else ∑ x : Letter b, R.free i x
def c₀ (b : ℕ) (i : Letter a) : ℕ := if center i then 0 else ∑ x : Letter b, R.count i x

variable (V : Valuation)

lemma tail_price (hb : b ≤ 25) (i : Letter a) (x : Letter b) :
    V.mass (I b) (R.tailSet i x) = R.free i x * V.val (I b) + R.count i x := by
  by_cases h : R.allowed i x
  · by_cases j : R.stop i x
    · simp [tailSet,free,count,h,j]; exact V.mass_univ (I b)
    simp only [tailSet,free,count,h,j,true_and,not_false_eq_true,ite_true,ite_false,
      Nat.cast_zero,zero_mul,zero_add]
    let T := (I b).part {t | R.take i x t}
    obtain ⟨r,hr⟩ := rank_real (fun t : T => marked (high i) t.val)
    have e : DirectedOrder T.H r := by
      intro u v w h'
      have a (t : T) : legal (high i) t.val := (show R.take i x t.val from t.property).1
      rcases marks hb (a u) (a v) (a w) h' with a|a|⟨a,c⟩
      · exact .inl (hr u v a)
      · exact .inr (.inl (hr w v a))
      · exact .inr (.inr ⟨Subtype.ext a,Subtype.ext c⟩)
    change V.val T = _
    rw [V.ordered T e, sum_boole, Nat.cast_id]
    congr 1
    exact @Fintype.card_subtype (Letter b) _ (R.take i x) T.finite _
  · simp [tailSet,free,count,h]; exact V.mass_empty (I b)

lemma column_price (hb : b ≤ 25) (i : Letter a) :
    c₂ i * V.val (I b) ^ 2 + R.c₁ b i * V.val (I b) + R.c₀ b i ≤
      V.mass (I b ⊠ I b) (R.column b i) := by
  by_cases h : center i
  · simp [c₂,c₁,c₀,column,h,V.multiply,sq]
  simp only [c₂,c₁,c₀,column,h,ite_false,Nat.cast_zero,zero_mul,zero_add,Nat.cast_sum,
    sum_mul,← sum_add_distrib,← R.tail_price V hb]
  refine V.sections (I b) (I b) {w | w.2 ∈ R.tailSet i w.1} (marked (high i)) ?_
  intro x hx y hy z hz he
  have a (w : I b ⊠ I b) (hw : w.2 ∈ R.tailSet i w.1) : legal (high i) w.1 := by
    unfold tailSet at hw
    split at hw
    · rename_i h'
      exact h'.1
    · contradiction
  exact marks hb (a x hx) (a y hy) (a z hz) he.1

def Counts (a b m n l : ℕ) : Prop :=
  (∑ i : Letter a, c₂ i) = m ∧ (∑ i : Letter a, R.c₁ b i) = n ∧
  (∑ i : Letter a, R.c₀ b i) = l

theorem payment (ha : a ≤ 25) (hb : b ≤ 25) (hf : ConvexScore R.first) (hg : ConvexScore R.last)
    {m n l : ℕ} (c : R.Counts a b m n l) :
    m * V.val (I b)^2 + n * V.val (I b) + l ≤ V.val (I a) * V.val (I b)^2 := by
  let T : Set (I a ⊠ (I b ⊠ I b)) := {w | w.2 ∈ R.column b w.1}
  have e := V.sections (I b ⊠ I b) (I a) T (fun i : Letter a => -(i.val : ℝ)) (by
    intro x hx y hy z hz he
    simp only [neg_lt_neg_iff,Nat.cast_lt]
    exact R.outer ha hb hf hg hx hy hz he.1 he.2.1 he.2.2)
  have q := (sum_le_sum (fun i _ => R.column_price V hb i)).trans e
  have h := q.trans (V.mono (G := (I a ⊠ (I b ⊠ I b)).part T)
    (F := I a ⊠ (I b ⊠ I b)) (f := fun x => x.val) (fun _ _ _ e => e))
  change (∑ i : Letter a, (c₂ i * V.val (I b)^2 + R.c₁ b i * V.val (I b) + R.c₀ b i)) ≤
    V.val (I a ⊠ (I b ⊠ I b)) at h
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← Nat.cast_sum,← Nat.cast_sum,
    ← Nat.cast_sum, c.1, c.2.1, c.2.2, V.multiply, V.multiply,← sq] at h
  exact h

lemma eval_sum (f : Letter a → ℕ) :
    ∑ x, f x = ((List.finRange (51+a)).map f).sum := by
  rw [← List.sum_toFinset f (List.nodup_finRange _),List.toFinset_finRange]

end Rule
end Shannon.Example
