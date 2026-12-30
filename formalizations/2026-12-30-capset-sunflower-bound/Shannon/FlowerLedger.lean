module

public import Shannon.FlowerBasic

@[expose] public section

/-!
# From a sum of comparisons to a capacity bound

At the end all local columns must balance. For global columns we pay
for the sum of the absolute discrepancies, using a common bound on
the absolute values of the log prices. The final test is strict.
-/

namespace Shannon.Flower.Stream

def radius : ℕ := 64

def residueN : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, a, b => (a%radix-b%radix) + (b%radix-a%radix) + residueN n (a/radix) (b/radix)

def residue (p : Columns) := residueN columns p.credit p.debit

private theorem residue_sum (n : ℕ) (f g : (ℕ → ℕ))
    (hf : ∀ i < n, f i < radix) (hg : ∀ i < n, g i < radix) :
    residueN n (pack n f) (pack n g) =
      ∑ i ∈ Finset.range n, ((f i-g i)+(g i-f i)) := by
  induction n generalizing f g with
  | zero => simp [residueN]
  | succ n ih =>
    have d := digit n (hf 0 (by omega))
    have e := digit n (hg 0 (by omega))
    rw [residueN,d.1,d.2,e.1,e.2,ih _ _ (fun i hi => hf (i+1) (by omega))
      (fun i hi => hg (i+1) (by omega)),Finset.sum_range_succ',add_comm]

lemma Columns.Value.residue_bound {x : ℕ → ℝ} {p : Columns} {v : ℝ}
    (hp : Value x p v) (hx : ∀ i, |x i| ≤ (radius : ℝ)) (h : p.bound < radix) :
    -((radius:ℝ)*residue p) ≤ v := by
  obtain ⟨f,g,hf,hg,e,rfl⟩ := hp
  rw [residue,hf,hg,residue_sum _ _ _ (fun i hi => (e i hi).1.trans_lt h)
    (fun i hi => (e i hi).2.trans_lt h),Nat.cast_sum,Finset.mul_sum,← Finset.sum_neg_distrib,Columns.dot]
  apply Finset.sum_le_sum
  intro i _
  have k (a b : ℕ) : |(a:ℝ) - b| ≤ (↑(a-b):ℝ) + ↑(b-a) := by
    rcases le_total a b with h|h
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_add,Nat.cast_sub h,abs_sub_comm,
        abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h))]
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,add_zero,Nat.cast_sub h,
        abs_of_nonneg (by exact sub_nonneg.mpr (by exact_mod_cast h))]
  have m := (abs_mul _ (x i)).trans_le (mul_le_mul (k (f i) (g i)) (hx i) (abs_nonneg _)
    (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  rw [Nat.cast_add,mul_comm]
  exact (abs_le.mp m).1

def Bill.wins (a : Bill) : Bool :=
  decide (a.main.bound < radix ∧ a.aux.bound < radix ∧ a.aux.credit = a.aux.debit ∧
    a.loss + precision * (radius * residue a.main) < a.gain)

end Shannon.Flower.Stream

namespace Shannon.Flower.Wide
open Tensor Target
open Shannon.Flower.Stream

lemma Panel.bounded {b : Book} (M : Panel b) (i : ℕ) : |M.delta.price i| ≤ (radius:ℝ) := by
  obtain ⟨h,g⟩ := M.range i
  have hp : 0 < M.coord i := lt_of_lt_of_le (by norm_num) h
  have e : (2:ℝ)^radius ≤ Real.exp (radius:ℝ) := by
    have d : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    simpa using (pow_le_pow_left₀ (by norm_num) d radius).trans_eq
      (Real.exp_nat_mul 1 radius).symm
  change |Real.log (M.coord i)| ≤ _
  rw [abs_le,neg_le,← Real.log_inv,Real.log_le_iff_le_exp (inv_pos.mpr hp),
    Real.log_le_iff_le_exp hp]
  refine ⟨le_trans ?_ e, g.trans ((by norm_num [radius] : (128:ℝ) ≤ 2^radius).trans e)⟩
  rw [inv_le_comm₀ hp (by positivity)]
  exact le_trans (by norm_num [radius]) h

theorem no_win {b : Book} {M : Panel b} {a : Bill}
    (h : a.Sound M.delta 0) (hw : a.wins = true) : False := by
  obtain ⟨hp,hq,e,g⟩ := of_decide_eq_true hw
  have hg : (a.loss:ℝ) + precision * (radius * residue a.main) < a.gain := by exact_mod_cast g
  obtain ⟨u,v,hu,hv,k⟩ := h M.delta.saved (fun _ _ => rfl)
  rw [hv.cancel hq e] at k
  linarith only [k,hg,mul_le_mul_of_nonneg_left (hu.residue_bound M.bounded hp) precision_pos.le]

/-- A subtotal is checked by recomputing it in the kernel. -/
abbrev Data := ℕ × ℕ × ℕ × ℕ × ℕ

/-!
# Sparse subtotals

Write only the nonzero blocks, in groups of sixteen columns. The list
is computed while elaborating the certificate. Its correctness is
checked by comparing the reconstructed integers with the original
sums inside the kernel.
-/

namespace Pages

def width : ℕ := 1152

def split : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n+1, i, x =>
      let y := x % (2^width)
      let rest := split n (i+1) (x >>> width)
      if y = 0 then rest else ((y <<< 10) + i) :: rest

def join : List ℕ → ℕ
  | [] => 0
  | x :: l => ((x >>> 10) <<< (width * (x%1024))) ||| join l

abbrev Summary := List ℕ × List ℕ × ℕ × ℕ × ℕ

def write (a : Bill) : Summary :=
  (split 512 0 a.main.credit, split 512 0 a.main.debit, a.main.bound, a.gain, a.loss)

def read (t : Summary) : Data :=
  (join t.1, join t.2.1, t.2.2)

end Pages

def asBill (t : Data) : Bill :=
  let (c,d,m,g,l) := t
  ⟨⟨c,d,m⟩,.zero,g,l⟩

def agrees (a : Bill) (t : Data) : Bool :=
  a.main.credit == t.1 && a.main.debit == t.2.1 && a.main.bound == t.2.2.1 &&
    a.gain == t.2.2.2.1 && a.loss == t.2.2.2.2 &&
    a.aux.credit == 0 && a.aux.debit == 0 && a.aux.bound == 0

lemma agrees_eq {a : Bill} {t : Data} (h : agrees a t) : a = asBill t := by
  rcases a with ⟨⟨_,_,_⟩,⟨_,_,_⟩,_,_⟩
  rcases t with ⟨_,_,_,_,_⟩
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

def Checked (b : Book) (t : Bill) := ∀ M : Panel b, M.level = 0 → t.Sound M.delta 0

lemma Checked.plus {b : Book} {u v : Bill} (hu : Checked b u) (hv : Checked b v) :
    Checked b (u.add v) := fun M e => ((hu M e).add (hv M e)).mono (add_zero _).le

lemma Checked.freeze {b : Book} {u : Bill} {t : Data} (h : Checked b u)
    (test : agrees u t = true) : Checked b (asBill t) := agrees_eq test ▸ h

variable {α : Type} (price : Book → α → Quote) (b : Book)

def batch : List (ℕ × ℕ × α) → Bill
  | [] => .zero
  | (n,t,a)::l => ((price b a).pay n t).add (batch l)

theorem check (good : ∀ (M : Panel b) a, M.L (price b a) 1)
    (l : List (ℕ × ℕ × α)) : Checked b (batch price b l) := by
  induction l with
  | nil => exact fun _ _ => Bill.sound_zero
  | cons v l ih =>
    obtain ⟨n,t,a⟩ := v
    exact Checked.plus (fun M _ => (good M a).pay n t le_rfl) ih

/-- Add the transaction arising from a hypothetical upper bound. -/
def withTarget (b : Book) (wt n d : ℕ) (t : Bill) :=
  t.add (((b.point 3)*Quote.ratio d n).pay wt 0)

theorem lower
    {b : Book} {t : Bill} (ht : Checked b t) (wt : ℕ)
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (high : (n:ℝ)/d ≤ 2)
    (checked : (withTarget b wt n d t).wins = true) :
    (n:ℝ)/d < capacity S2 := by
  by_contra! he
  obtain ⟨V⟩ := global_exists (Binary.sun 1)
  have upper : S V 1 1 ≤ 2 := by
    rw [congrFun (section_one V) 1,Binary.exact_sunflower]
    exact he.trans high
  let M := Panel.make b V upper
  have h : S M.V 1 1 * ((d:ℝ)/n) ≤ 1 := by
    rw [congrFun (section_one M.V) 1,Binary.exact_sunflower,← mul_div_assoc,
      div_le_one (by positivity)]
    exact (le_div_iff₀ (by positivity)).mp he
  have p := (M.sigma.mul (Quote.Valid.ratio (m := d) hn)).pay wt 0 h
  have z := (ht M rfl).add p
  rw [add_zero] at z
  exact no_win z checked

end Shannon.Flower.Wide
