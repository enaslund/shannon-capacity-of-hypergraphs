module

public import CompleteGraph.Progress.Numbers
public import CompleteGraph.CheckedTable

@[expose] public section

/-!
# Verification of a chain of quadratic pieces

Each entry selects one of the same supporting lines used in the
finite lower bounds. All inequalities are checked with natural numbers.
-/

namespace Shannon.Complete.Growth.Curve
open Ladder Flower.Stream

structure Point where
  x : ℕ
  t : ℕ
deriving DecidableEq

structure Link where
  dest : Point
  index : ℕ
  depth : ℕ
  r : ℕ
  s : ℕ
  L : ℕ
  H : ℕ

def Link.row (l : Link) : Line := lines.getD l.index ⟨0,0,0⟩

def Fits (a b : Point) (l : Link) : Prop :=
  0 < a.x ∧ a.x < b.x ∧ den ≤ b.t ∧ b.t ≤ a.t ∧
  0 < l.s ∧ l.s ≤ l.r ∧ a.t + a.x*(l.r+l.s) = b.t + b.x*(l.r+l.s) ∧
  l.index < lines.length ∧ Paid l.row l.depth a.x l.r ∧ Paid l.row l.depth b.x l.s ∧
  Steep l.row l.depth a.x l.r ∧ Steep l.row l.depth b.x l.s ∧ 3*b.x*l.r ≤ b.t ∧
  l.L + (ratio (2*unit) (a.x+b.x)).loss ≤ (ratio (2*unit) (a.x+b.x)).gain ∧
  (ratio (2*den) (a.t+b.t)).loss ≤ (ratio (2*den) (a.t+b.t)).gain + l.H ∧
  Affordable (a.x+b.x) (a.t+b.t) l.L l.H a.x a.t ∧
  Affordable (a.x+b.x) (a.t+b.t) l.L l.H b.x b.t

instance (a b : Point) (l : Link) : Decidable (Fits a b l) := by
  unfold Fits; infer_instance

lemma from_link {a b : Point} {l : Link} (h : Fits a b l) :
    Curve (coord a.x) (coord b.x) (time a.t) (time b.t) := by
  obtain ⟨ha,hab,hb,hv,hs,hrs,he,hi,hr₁,hr₂,st₁,st₂,sl,hl,hh,hp,hq⟩ := h
  have ht : 1 ≤ time b.t := (one_le_div den_pos).mpr (by exact_mod_cast hb)
  have hu : time b.t ≤ time a.t :=
    div_le_div_of_nonneg_right (by exact_mod_cast hv) den_pos.le
  have ab := coord_lt hab
  have H : l.row.Valid := by
    rw [Link.row, List.getD_eq_getElem _ _ hi]
    exact valid _ (List.getElem_mem _)
  apply segment (coord_pos ha) ab (zero_lt_one.trans_le ht) (coord_pos hs) (coord_le hrs)
    (duration he)
  · have ap : 0 < a.x+b.x := by omega
    have den₀ : 0 < den := by decide
    have tp : 0 < a.t+b.t := by omega
    have lo := LogBounds.lower (2*unit) (a.x+b.x) l.L ⟨by decide,ap,hl⟩
    have up := LogBounds.upper (a.t+b.t) (2*den) l.H ⟨tp,by decide,hh⟩
    have p₁ := affordable ap tp hp
    have p₂ := affordable ap tp hq
    rw [coord_add,time_add] at p₁ p₂
    apply chord (coord_pos ha) ab.le ht hu _ _ p₁ p₂
    · rw [← coord_add,coord,div_div_eq_mul_div]
      push_cast at lo ⊢
      exact lo
    · rw [← time_add,time,div_div,mul_comm (den:ℝ)]
      push_cast at up ⊢
      exact up
  · exact slow sl
  · have hl : (l.row.p:ℝ)/(l.row.p+l.row.q:ℝ) ≤ 1 :=
      (div_le_one (by exact_mod_cast H.1 : 0 < (l.row.p:ℝ)+l.row.q)).mpr
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact fun t x ht hu => priced_line H.2 hl ab.le (paid H hr₁) (paid H hr₂)
      (coord_le hrs) (coord_pos hs) (steep H st₁) (steep H st₂) ht hu

def check (a b : Point) : List Link → Bool
  | [] => decide (a = b)
  | l :: ls => decide (Fits a l.dest l) && check l.dest b ls

theorem sound {a b : Point} {ls : List Link} (h : check a b ls = true) :
    a = b ∨ a.x < b.x ∧ Curve (coord a.x) (coord b.x) (time a.t) (time b.t) := by
  induction ls generalizing a with
  | nil => exact Or.inl (of_decide_eq_true h)
  | cons l ls ih =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    have step : Fits a l.dest l := of_decide_eq_true u
    have lt := step.2.1
    right
    rcases ih v with rfl|⟨ht,curve⟩
    · exact ⟨lt,from_link step⟩
    · exact ⟨lt.trans ht,join (coord_le lt.le) (coord_le ht.le) (from_link step) curve⟩

end Shannon.Complete.Growth.Curve
