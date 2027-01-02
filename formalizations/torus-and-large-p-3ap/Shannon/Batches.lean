module

public import Shannon.Collection

@[expose] public section

/-!
# Independent batches of columns

Only a quadratic lower bound and the increment have to pass from
one batch to the next. This keeps the working space of a kernel
check independent of the total number of columns.
-/

namespace Shannon
open Set

def Edge.subinterval (n i : ℕ) : Edge :=
  ⟨Exact.fraction i n,Exact.fraction (i+1) n⟩

lemma Edge.unit_interval {n i : ℕ} (hi : i < n) : (Edge.subinterval n i).unit = true := by
  have hn := Nat.zero_lt_of_lt hi
  have h := Exact.in_unit hn hi.le
  have g := Exact.in_unit hn hi
  simp only [Edge.unit,Edge.le,Edge.subinterval,Bool.and_eq_true,Exact.le_iff]
  change ((0:Exact).real ≤ _ ∧ (0:Exact).real ≤ _) ∧
    (_ ≤ (1:Exact).real ∧ _ ≤ (1:Exact).real)
  simpa using And.intro (And.intro h.1 g.1) (And.intro h.2 g.2)

def Revenue.le (x y : Revenue) :=
  x.base.values.le y.base.values && Exact.le y.base.err x.base.err && Exact.le x.extra y.extra

lemma Revenue.mono {x y : Revenue} {v s} (h : x.le y) (hv : v ∈ Icc (0:ℝ) 1) (hs : 1 ≤ s) :
    x.eval v s ≤ y.eval v s := by
  simp only [le,Bool.and_eq_true,Exact.le_iff] at h
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub (Edge.mono hv h.1.1)
    (mul_le_mul_of_nonneg_left h.1.2 (weight_pos hv))) (zero_le_one.trans hs))
    (mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hs))

namespace Row

abbrev Totals := ℕ → Revenue

namespace Batch
variable (A : Register) (joint : Bool) (R : Ramp) (n : ℕ) (l r : Edge) (T : Totals)

def place (r : Edge) : Edge → List Cell → Bool
  | b, [] => b.le r
  | b, K::t => b.le K.l && K.verify R A joint && place r K.r t

def checks (I : Edge) (cs : List Cell) :=
  cs.all (fun K => K.check A joint R I)

def sum (I : Edge) : List Cell → Revenue
  | [] => 0
  | K::t => K.revenue A joint R I + sum I t

def verify (cs : List Cell) :=
  place A joint R r l cs && scan (fun i =>
    let I := Edge.subinterval n i
    checks A joint R I cs && (T i).le (sum A joint R I cs)) n

noncomputable section
variable [regime : Policy]

def Earns :=
  ∀ D : Stage A, (joint = false → regime.split) → ∀ i < n, ∀ v ∈ Icc (0:ℝ) 1,
    let w := (Edge.subinterval n i).eval v
    ∀ d : (R.atRow w).Fits D.law,
      D.a/(2*A.p.c.real)*(T i).eval v D.s ≤
        (D.stream d R.m.real).pay ((R.lo+l).eval w) ((R.lo+r).eval w)

variable {A joint R n l r T} {I : Edge} {v : ℝ}

lemma collect (D : Stage A) (mode : joint = false → regime.split)
    (hi : I.unit) (hv : v ∈ Icc (0:ℝ) 1) (d : (R.atRow (I.eval v)).Fits D.law)
    {cs : List Cell} (p : place A joint R r l cs) (c : checks A joint R I cs) :
    D.a/(2*A.p.c.real)*(sum A joint R I cs).eval v D.s ≤
      (D.stream d R.m.real).pay ((R.lo+l).eval (I.eval v)) ((R.lo+r).eval (I.eval v)) := by
  have hw := Edge.within hi hv
  induction cs generalizing l with
  | nil =>
    simp only [sum,Revenue.eval_zero,mul_zero]
    apply Stream.nonneg
    rw [Edge.eval_add,Edge.eval_add]
    exact add_le_add le_rfl (Edge.mono hw p)
  | cons K cs ih =>
    simp only [place,Bool.and_eq_true] at p
    simp only [checks,List.all_cons,Bool.and_eq_true] at c
    have ht := K.bound D mode p.1.2 c.1 hi hv d
    rw [sum,Revenue.eval_add,mul_add]
    refine (add_le_add ht (ih p.2 c.2)).trans ?_
    unfold Cell.high
    rw [Stream.add]
    apply Stream.subpay _ _ le_rfl
    rw [Cell.low,Edge.eval_add,Edge.eval_add]
    exact add_le_add le_rfl (Edge.mono hw p.1.1)

theorem earned {cs : List Cell} (h : verify A joint R n l r T cs) :
    Earns A joint R n l r T := by
  simp only [verify,Bool.and_eq_true,scan_iff] at h
  intro D mode i hi v hv w d
  obtain ⟨hc,he⟩ := h.2 i hi
  refine le_trans (mul_le_mul_of_nonneg_left (Revenue.mono he hv D.hs.1)
    (div_nonneg D.ha.1.le (mul_nonneg (by norm_num) D.cp.le))) ?_
  exact collect D mode (Edge.unit_interval hi) hv d h.1 hc

theorem Earns.join {m U} (h : Earns A joint R n l m T) (g : Earns A joint R n m r U) :
    Earns A joint R n l r (fun i => T i + U i) := by
  intro D mode i hi v hv w d
  rw [Revenue.eval_add,mul_add]
  exact (add_le_add (h D mode i hi v hv d) (g D mode i hi v hv d)).trans_eq
    (Stream.add _ _ _ _)

end
end Batch
end Row
end Shannon
