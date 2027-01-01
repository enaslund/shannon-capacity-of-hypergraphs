module

public import F11.Rules
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Why the certificate suffices

Take the log displacement of each variable from its reference price.
The tangent bound log z ≤ z − 1 turns each rule into a lower bound on
the growth of a linear form in these displacements. Exact balance gives
the very same form at the next time, so strict gain precludes a bounded
sequence of positive solutions.
-/

@[expose] public section
noncomputable section
namespace Shannon.F11.Flow
open Real

variable {ref : ℕ → ℕ} {x y : ℕ → ℝ} {r : Rule} {s : List ℕ}

def disp (ref : ℕ → ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  log (x i) - log ((ref i : ℝ) / U)

private lemma mon_pos (hx : ∀ i, 0 < x i) (s : List ℕ) : 0 < mon x s := by
  apply List.prod_pos
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact hx i

private lemma ref_pos (hp : ∀ i, 0 < ref i) (s : List ℕ) : 0 < (s.map ref).prod := by
  apply List.prod_pos
  intro a ha
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact hp i

lemma unit_pos : 0 < U := by decide +kernel

private lemma num_pos (hp : ∀ i, 0 < ref i) (s : List ℕ) : (0:ℝ) < num ref s := by
  exact_mod_cast mul_pos (ref_pos hp s) (pow_pos unit_pos (4-s.length))

private lemma log_word (hp : ∀ i, 0 < ref i) (hx : ∀ i, 0 < x i) (hs : s.length ≤ 4) :
    (s.map (disp ref x)).sum = log (mon x s) - log (num ref s) + 4 * log U := by
  have h : (s.map (disp ref x)).sum =
      log (mon x s) - log ((s.map ref).prod : ℝ) + s.length * log U := by
    clear hs
    induction s with
    | nil => simp [mon]
    | cons i s ih =>
      have a := mon_pos hx s
      have b : (0:ℝ) < (s.map ref).prod := by exact_mod_cast ref_pos hp s
      have c : (0:ℝ) < ref i := by exact_mod_cast hp i
      have d : (0:ℝ) < U := by exact_mod_cast unit_pos
      simp only [List.map_cons,List.sum_cons,List.length_cons,List.prod_cons,ih,
        disp,show mon x (i :: s) = x i * mon x s from rfl,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
        log_div c.ne' d.ne',log_mul (hx i).ne' a.ne',log_mul c.ne' b.ne']
      ring
  have b : (0:ℝ) < (s.map ref).prod := by exact_mod_cast ref_pos hp s
  have c : (0:ℝ) < U := by exact_mod_cast unit_pos
  rw [h,num,Nat.cast_mul,Nat.cast_pow,log_mul b.ne' (pow_pos c _).ne',log_pow,Nat.cast_sub hs]
  norm_num
  ring

private lemma term_bound (hp : ∀ i, 0 < ref i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hs : Small r) (t : Term) (ht : t ∈ r.output) :
    (weight ref r t : ℝ) + weight ref r t * (t.vars.map (disp ref x)).sum ≤
      weight ref r t * (r.input.map (disp ref y)).sum +
        ((debt ref r : ℝ) / mon y r.input) * (t.mult * mon x t.vars) := by
  have a := mon_pos hx t.vars
  have b := mon_pos hy r.input
  have c := num_pos hp r.input
  have d := num_pos hp t.vars
  let z := mon x t.vars * num ref r.input / (mon y r.input * num ref t.vars)
  have hz : 0 < z := div_pos (mul_pos a c) (mul_pos b d)
  have logz : log z = (t.vars.map (disp ref x)).sum - (r.input.map (disp ref y)).sum := by
    rw [log_word hp hx (hs.2 t ht),log_word hp hy hs.1]
    unfold z
    rw [log_div (mul_pos a c).ne' (mul_pos b d).ne',log_mul a.ne' c.ne',log_mul b.ne' d.ne']
    ring
  have hw : (weight ref r t : ℝ) ≤ (r.scale : ℝ) * t.mult * num ref t.vars := by
    exact_mod_cast Nat.sub_le (r.scale * t.mult * num ref t.vars) t.drop
  have h := mul_le_mul_of_nonneg_right hw hz.le
  have e : (r.scale : ℝ) * t.mult * num ref t.vars * z =
      ((debt ref r : ℝ) / mon y r.input) * (t.mult * mon x t.vars) := by
    rw [debt,Nat.cast_mul]
    unfold z
    field_simp
  rw [e] at h
  have h' := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hz)
    (Nat.cast_nonneg (α := ℝ) (weight ref r t))
  rw [logz] at h'
  linarith only [h,h']

private lemma rule_bound (hp : ∀ i, 0 < ref i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hs : Small r) (h : Fits x y r) :
    (mass ref r : ℝ) + outgoing ref (disp ref x) r ≤
      incoming ref (disp ref y) r + debt ref r := by
  have h' := List.sum_le_sum (term_bound hp hx hy hs)
  have b := mon_pos hy r.input
  have k := mul_le_mul_of_nonneg_left h
    (div_nonneg (Nat.cast_nonneg (α := ℝ) (debt ref r)) b.le)
  rw [div_mul_cancel₀ _ b.ne'] at k
  simp only [List.sum_map_add,List.sum_map_mul_left,List.sum_map_mul_right] at h'
  simp only [outgoing,incoming,mass,Nat.cast_list_sum,List.map_map,Function.comp_def]
  exact h'.trans (add_le_add le_rfl k)


variable {rs : List Rule} {d : ℕ}

private def potential (ref : ℕ → ℕ) (rs : List Rule) (x : ℕ → ℝ) :=
  (rs.map (incoming ref (disp ref x))).sum

private lemma step (c : Certificate ref d rs) (hp : ∀ i, 0 < ref i)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (fixed : ∀ i, d ≤ i → x i = ↑(ref i) / U)
    (h : ∀ r ∈ rs, Fits x y r) :
    (↑(rs.map (mass ref)).sum : ℝ) + potential ref rs x ≤
      potential ref rs y + (rs.map (debt ref)).sum := by
  have k := List.sum_le_sum (fun r hr => rule_bound hp hx hy (c.small r hr) (h r hr))
  unfold potential
  rw [c.conserve (x := disp ref x) (fun i hi => sub_eq_zero.mpr (congrArg log (fixed i hi)))]
  simp only [List.sum_map_add,Nat.cast_list_sum,List.map_map,Function.comp_def] at k ⊢
  exact k

private lemma mono (ref : ℕ → ℕ) (rs : List Rule) (hx : ∀ i, 0 < x i)
    (hle : ∀ i, x i ≤ y i) : potential ref rs x ≤ potential ref rs y := by
  refine List.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (List.sum_le_sum ?_) (by positivity)
  intro i _
  exact sub_le_sub (log_le_log (hx i) (hle i)) le_rfl

/-- Bounded positive solutions at all times contradict a strictly profitable circulation. -/
theorem Certificate.impossible (c : Certificate ref d rs) (hp : ∀ i, 0 < ref i)
    (X : ℕ → ℕ → ℝ) (Y : ℕ → ℝ)
    (pos : ∀ n i, 0 < X n i) (le : ∀ n i, X n i ≤ Y i)
    (fixed : ∀ n i, d ≤ i → X n i = ↑(ref i) / U)
    (fits : ∀ n r, r ∈ rs → Fits (X n) (X (n+1)) r) : False := by
  let g := (↑(rs.map (mass ref)).sum : ℝ) - (rs.map (debt ref)).sum
  have hg : 0 < g := sub_pos.mpr (by exact_mod_cast c.gain)
  have grow (n : ℕ) : (n : ℝ) * g + potential ref rs (X 0) ≤ potential ref rs (X n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := step c hp (pos n) (pos (n+1)) (fixed n) (fits n)
      rw [Nat.cast_succ,add_mul,one_mul]
      unfold g at ih ⊢
      linarith only [ih,h]
  obtain ⟨n,hn⟩ := exists_nat_gt ((potential ref rs Y - potential ref rs (X 0)) / g)
  exact (not_lt.mpr ((grow n).trans (mono ref rs (pos n) (le n))))
    (sub_lt_iff_lt_add.mp ((div_lt_iff₀ hg).mp hn))

end Shannon.F11.Flow
