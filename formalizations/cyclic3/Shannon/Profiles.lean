module

public import Shannon.Contacts
public import Shannon.PlanPrices
public import Shannon.Slopes
public import Shannon.Laurent

/-!
# Coordinates and supporting forms used by the comparisons

The first four variables are 1/t, λ, σ, 1/p. All subsequent variables
come in pairs, with one pair per normalized contact. Even contact
indices refer to B and odd ones to F. Symmetry has already combined
the two equal arms of each F contact.
-/

@[expose] public section
namespace Shannon.Certificate
open Laurent

/-- Store each positive count minus one. -/
abbrev Samples := ℕ → ℕ × ℕ

def key (signed : Bool) (i : ℕ) := 2*i + signed.toNat
def kind (k : ℕ) := k%2 == 1

@[simp] lemma kind_key (s : Bool) (i : ℕ) : kind (key s i) = s := by
  cases s <;> simp [kind,key,Nat.add_mod]

def freq (c : Samples) (k : ℕ) (right : Bool) : Term :=
  let a := (c k).1+1
  let b := (c k).2+1
  .rat (if right then b else a) (a+b)

def d (s : Bool) (i : ℕ) : Term := .var (2 * key s i + 5)
def e (s : Bool) (i : ℕ) : Term := .var (2 * key s i + 1 + 5)

abbrev Form := Term × Term

/-- Form zero is the one-sided slope form. Form i+1 touches contact i. -/
def form (c : Samples) (s : Bool) : ℕ → Form
  | 0 => if s then (.var 3,1) else (1,.var 2)
  | i + 1 =>
    let k := key s i
    (freq c k false * .inv (2*k+5), freq c k true * .inv (2*k+1+5))

def dot (f : Form) (u v : Poly) : Poly := f.1 • u + f.2 • v

/-- Under the negation of the desired bound, every variable is at
least its stated lower bound, and at most one. -/
def lower (c : Samples) : ℕ → Term
  | 0 => 1
  | 1 => .rat (10^15) 1902864213691959
  | 2 | 3 => .rat 1 2
  | 4 => .rat 1 3
  | i+5 => freq c (i/2) (kind i)

def fixTerm (c : Samples) (i : ℕ) (pos : Bool) : Term :=
  if pos then lower c i * .inv i else .var i

noncomputable section

def target : ℝ := 1902864213691959 / 10^15

def price (V : Valuation) (s : Bool) := if s then V.F else V.B

lemma gauge (V : Valuation) (s : Bool) : Gauge (price V s) := by
  cases s
  · exact V.B_gauge
  · exact V.F_gauge

variable (c : Samples) (V : Valuation)

/-- Frequencies are rational constants. -/
def prob (k : ℕ) (b : Bool) := (freq c k b).eval (fun _ => 1)

lemma eval_freq (x : Point) (k : ℕ) (b : Bool) : (freq c k b).eval x = prob c k b := rfl

lemma prob_pos (k : ℕ) (b : Bool) : 0 < prob c k b := by
  cases b <;> simp [prob,freq,Term.eval] <;> positivity

lemma prob_sum (k : ℕ) : prob c k false + prob c k true = 1 := by
  simp only [prob,freq,Term.eval, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  rw [← add_div, div_self (by positivity)]

lemma sample_exists (k : ℕ) : ∃ z : ℝ × ℝ,
    Touch (price V (kind k)) (prob c k false) (prob c k true) z.1 z.2 := by
  obtain ⟨x,y,h⟩ := (gauge V (kind k)).contact (prob_pos c k false)
    (prob_pos c k true) (prob_sum c k)
  exact ⟨(x,y),h⟩

def sample (k : ℕ) : ℝ × ℝ := (sample_exists c V k).choose

lemma touch (k : ℕ) : Touch (price V (kind k)) (prob c k false) (prob c k true)
    (sample c V k).1 (sample c V k).2 := (sample_exists c V k).choose_spec

def point : Point
  | 0 => 1
  | 1 => V.t⁻¹
  | 2 => V.lam
  | 3 => V.sig
  | 4 => Marker.r V
  | i+5 => if kind i then (sample c V (i/2)).2 else (sample c V (i/2)).1

lemma point_pos : Positive (point c V) := by
  rintro (_|_|_|_|_|i)
  · exact zero_lt_one
  · exact inv_pos.mpr V.t_pos
  · exact V.lam_pos
  · exact V.sig_pos
  · exact Marker.r_pos V
  · rw [point]; split
    · exact (prob_pos _ _ _).trans_le (touch c V _).right
    · exact (prob_pos _ _ _).trans_le (touch c V _).left

lemma point_upper (i : ℕ) : point c V i ≤ 1 := by
  match i with
  | 0 => exact le_rfl
  | 1 => exact inv_le_one_of_one_le₀ V.t_bounds.1
  | 2 => exact V.lam_bounds.2
  | 3 => exact V.sig_bounds.2
  | 4 => exact inv_le_one_of_one_le₀ V.p_bounds.1
  | i+5 =>
    have G := gauge V (kind (i/2))
    rw [point]; split
    · exact (G.right _ _).trans_eq (touch c V _).unit
    · exact (G.left _ _).trans_eq (touch c V _).unit

lemma point_lower (ht : V.t ≤ target) (i : ℕ) : (lower c i).eval (point c V) ≤ point c V i := by
  match i with
  | 0 => rw [lower, Term.eval_one]; exact le_rfl
  | 1 =>
    have h := one_div_le_one_div_of_le V.t_pos ht
    rw [lower,Term.eval,point]
    norm_num [target] at h ⊢
    exact h
  | 2 => simpa [point,lower,Term.eval] using V.lam_bounds.1
  | 3 => simpa [point,lower,Term.eval] using V.sig_bounds.1
  | 4 =>
    have h := one_div_le_one_div_of_le V.p_pos V.p_bounds.2
    simpa [point,lower,Term.eval,Marker.r,one_div] using h
  | i+5 =>
    rw [lower, eval_freq, point]
    cases h : kind i
    · exact (touch c V _).left
    · exact (touch c V _).right

lemma fix_bound (ht : V.t ≤ target) (i : ℕ) (s : Bool) :
    (fixTerm c i s).eval (point c V) ≤ 1 := by
  cases s
  · exact point_upper c V _
  · change (lower c i).eval _ * (point c V i)⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_iff₀ (point_pos c V i), one_mul]
    exact point_lower c V ht _

lemma point_left (k : ℕ) : point c V (2*k+5) = (sample c V k).1 := by
  rw [point, show kind (2*k) = false by simp [kind],
    show (2*k)/2 = k by omega]; rfl

lemma point_right (k : ℕ) : point c V (2*k+1+5) = (sample c V k).2 := by
  rw [point, show kind (2*k+1) = true by simp [kind,Nat.add_mod],
    show (2*k+1)/2 = k by omega]; rfl

local notation "X" => point c V

lemma contact (s : Bool) (i : ℕ) :
    Touch (price V s) (prob c (key s i) false) (prob c (key s i) true)
      ((d s i).eval X) ((e s i).eval X) := by
  rw [d,e,Term.eval,Term.eval,point_left,point_right]
  simpa only [kind_key] using touch c V (key s i)

lemma support (s : Bool) (j : ℕ) :
    Supports (price V s) ((form c s j).1.eval X) ((form c s j).2.eval X) := by
  cases j with
  | zero =>
    cases s
    · simp only [form,Bool.false_eq_true,↓reduceIte,Term.eval_one,Term.eval,point]
      exact ⟨zero_le_one,V.lam_pos.le,fun ha hb => by rw [one_mul]; exact V.lam_support ha hb⟩
    · simp only [form,↓reduceIte,Term.eval_one,Term.eval,point]
      exact ⟨V.sig_pos.le,zero_le_one,fun ha hb => by
        rw [one_mul,add_comm]; exact V.sig_support ha hb⟩
  | succ i =>
    have h := (contact c V s i).support
    simp only [form,Term.eval_mul,eval_freq,Term.eval,← div_eq_mul_inv]
    exact h

lemma matched (s : Bool) (i : ℕ) :
    (form c s (i+1)).1.eval X * (d s i).eval X +
    (form c s (i+1)).2.eval X * (e s i).eval X = 1 := by
  have hd := (point_pos c V (2*key s i+5)).ne'
  have he := (point_pos c V (2*key s i+1+5)).ne'
  simp only [form,d,e,Term.eval_mul,eval_freq,Term.eval,← div_eq_mul_inv,
    div_mul_cancel₀ _ hd,div_mul_cancel₀ _ he]
  exact prob_sum _ _

lemma dot_bound (s : Bool) (j : ℕ) (u v : Poly) :
    (dot (form c s j) u v).eval X ≤ price V s (u.eval X) (v.eval X) :=
  (support c V s j).bound (u.nonneg (point_pos c V)) (v.nonneg (point_pos c V))

end
end Shannon.Certificate
