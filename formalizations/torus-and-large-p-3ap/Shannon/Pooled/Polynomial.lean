module

public import Shannon.Pooled.Iteration

@[expose] public section

/-!
# Rational polynomial tests on a segment

Substituting e = (a+b*z)/(1+z) maps the nonnegative half-line to
[a,b). At each step we clear one factor of 1+z. This needs only
addition and multiplication by an affine polynomial.
-/

namespace Shannon.Probe.Pooled
noncomputable section

abbrev Poly := List ℚ

namespace Poly

def val (z : ℝ) : Poly → ℝ
  | [] => 0
  | x::p => x + z*val z p

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p,b::q => (a+b)::add p q

def scale (a : ℚ) (p : Poly) := p.map (a*·)
def sub (p q : Poly) := add p (scale (-1) q)

def times (a b : ℚ) (p : Poly) := add (scale a p) (0::scale b p)

def powers (a b : ℚ) : ℕ → Poly
  | 0 => [1]
  | k+1 => times a b (powers a b k)

def pos : Poly → Bool
  | [] => false
  | h::t => decide (0 < h) && t.all (fun c => decide (0 ≤ c))

variable (z : ℝ)

@[simp] lemma val_add (p q) : val z (add p q) = val z p + val z q := by
  induction p generalizing q with
  | nil => simp [val,add]
  | cons x p ih =>
    cases q
    · simp [add,val]
    simp [add,val,ih]
    ring

@[simp] lemma val_scale (a p) : val z (scale a p) = (a:ℝ)*val z p := by
  induction p with
  | nil => simp [scale,val]
  | cons x p ih =>
    rw [show scale a (x::p) = (a*x)::scale a p from rfl,val,ih,val]
    push_cast
    ring

@[simp] lemma val_sub (p q) : val z (sub p q) = val z p - val z q := by
  simp [sub,sub_eq_add_neg]

@[simp] lemma val_times (a b p) : val z (times a b p) = ((a:ℝ)+z*b)*val z p := by
  simp [times,val]
  ring

@[simp] lemma val_powers (a b k) : val z (powers a b k) = ((a:ℝ)+z*b)^k := by
  induction k with
  | zero => simp [powers,val]
  | succ k ih => rw [powers,val_times,ih,pow_succ']

lemma positive (hz : 0 ≤ z) {p} (h : pos p) : 0 < val z p := by
  cases p with
  | nil => contradiction
  | cons x p =>
    simp only [pos,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    rw [val]
    apply add_pos_of_pos_of_nonneg (by exact_mod_cast h.1)
    apply mul_nonneg hz
    obtain ⟨_,h⟩ := h
    induction p with
    | nil => exact le_rfl
    | cons y p ih =>
      rw [val]
      exact add_nonneg (by exact_mod_cast h y (by simp))
        (mul_nonneg hz (ih fun t ht => h _ (List.mem_cons_of_mem _ ht)))

end Poly

end
end Shannon.Probe.Pooled
