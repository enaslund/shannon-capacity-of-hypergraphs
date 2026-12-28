module

public import Shannon.AdmFiber

@[expose] public section

/-!
# One table of signed and directional contacts

A prescription with zero center specifies the directional unit ball.
Each reference names an offset, checked against the frequency and letter
in the table. Tied signs at a signed contact use a single coordinate.
-/

namespace Shannon.Adm.Partition
open Tensor AdmCircuit

structure Ref where
  p : Frequency
  off : ℕ

structure Book where
  refs : List Ref
  anchor : Hint

def Book.hints (s : Book) : Hint :=
  s.anchor.map fun n => min Tangent.scale (max (10^11) n)

def Book.dirs (s : Book) := s.refs.filter fun r => r.p.a == 0

def Book.keys (s : Book) : List Slot :=
  (s.refs.flatMap fun r => r.p.slots).filter fun r =>
    decide (usable r ∧ (fraction r).2 ≤ 10^9)

noncomputable section
def market (V : Global adm) (s : Book) (f : Family) : ℕ → ℝ
  | 0 => lam V
  | 1 => nu V
  | 2 => (capacity (Ak 2))⁻¹
  | i+3 => (s.keys[i]?.map (amount f)).getD 1

def offset (s : Book) (x : ℕ → ℝ) (i : ℕ) :=
  Real.log (x i) - Real.log (((lookup s.hints i).getD Tangent.scale:ℝ) / Tangent.scale)

/-- Signed and directional contacts occupy the first three variables and
one variable for every active slot. Additional contacts can use any bounded
tail. For instance `AdmFourMarket` appends the coordinates on the even class. -/
structure Live (V : Global adm) (s : Book) (y : ℕ → ℝ) (f : Family) : Prop where
  hf : Realized V f
  eq : ∀ i, i < s.keys.length + 3 → y i = offset s (market V s f) i
  tail : ∀ i, s.keys.length + 3 ≤ i → |y i| ≤ (Tangent.radius : ℝ)

variable {V : Global adm} {s : Book} {y : ℕ → ℝ} {f : Family}

private lemma signed_range {f : Family} (hf : Realized V f) (s : Slot) (hs : usable s) :
    amount f s ∈ Set.Ioc (0:ℝ) 1 ∧
      ((fraction s).1 : ℝ) / (fraction s).2 ≤ amount f s := by
  obtain ⟨p,i⟩ := s
  obtain ⟨ht,hp,hi⟩ := hs
  change 0 < p.total at ht
  change 0 < p.raw i at hp
  change p.a = 0 → i ≠ 0 at hi
  have hx := hf p ht
  have hpos : 0 < p.prob i := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr ht)
  by_cases he : p.a = 0
  · simp only [IsContact,he,↓reduceIte] at hx
    have hb : p.prob i ≤ f p i ∧ f p i ≤ 2 := by
      specialize hi he
      fin_cases i
      · exact False.elim (hi rfl)
      · exact ⟨hx.2.le 0,hx.2.upper 0⟩
      · exact ⟨hx.2.le 1,hx.2.upper 1⟩
    simp only [fraction,amount,he,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat]
    rw [mul_comm (2:ℝ),← div_div]
    change _ ∧ p.prob i / 2 ≤ _
    exact ⟨⟨by linarith, by linarith⟩,by linarith⟩
  · simp only [IsContact,he,↓reduceIte] at hx
    simp only [fraction,amount,he,↓reduceIte]
    exact ⟨⟨hpos.trans_le (hx.1.le i),
      (Target.signed.lower V (f p) i).trans hx.1.unit.le⟩,hx.1.le i⟩

lemma Live.range (h : Live V s y f) (r : Slot) (hr : r ∈ s.keys) :
    amount f r ∈ Set.Ioc (0:ℝ) 1 ∧ ((fraction r).1:ℝ)/(fraction r).2 ≤ amount f r :=
  signed_range h.hf r (of_decide_eq_true (List.mem_filter.mp hr).2).1

lemma Live.limits (h : Live V s y f) (i) : market V s f i ∈ Set.Icc (1/10^9:ℝ) 1 := by
  have ha := (endpointLaws V).slope_lower
  match i with
  | 0 => exact ⟨by change 1/10^9 ≤ lam V; linarith,(endpointLaws V).slope_upper⟩
  | 1 =>
    change 1/10^9 ≤ nu V ∧ nu V ≤ 1
    constructor <;> linarith [lam_le V,nu_upper V,capacity_Ak_le_two 2]
  | 2 =>
    have hc : 1 ≤ capacity (Ak 2) := by linarith [baseline]
    refine ⟨?_,inv_le_one_of_one_le₀ hc⟩
    change 1/10^9 ≤ (capacity (Ak 2))⁻¹
    rw [← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [capacity_Ak_le_two 2])
  | i+3 =>
    rw [market]
    cases he : s.keys[i]? with
    | none => norm_num
    | some r =>
      have hr := List.mem_of_getElem? he
      obtain ⟨hr',hle⟩ := h.range r hr
      refine ⟨le_trans ?_ hle,hr'.2⟩
      obtain ⟨h₁,h₂⟩ := of_decide_eq_true (List.mem_filter.mp hr).2
      have hp : 0 < (fraction r).2 := by
        unfold fraction
        split <;> simp [h₁.1]
      have ht : 1 ≤ (fraction r).1 := h₁.2.1
      exact (one_div_le_one_div_of_le (show (0:ℝ) < (fraction r).2 by exact_mod_cast hp)
        (by exact_mod_cast h₂)).trans (div_le_div_of_nonneg_right
          (by exact_mod_cast ht) (by positivity))

open Tangent in
lemma reference (s : Book) (i : ℕ) :
    (((lookup s.hints i).getD scale:ℝ) / scale) ∈ Set.Icc (1/10^9:ℝ) 1 := by
  simp only [lookup_eq,Book.hints,List.getElem?_map]
  cases h : s.anchor[i]? with
  | none => norm_num [scale]
  | some a =>
    have lo : 10^11 ≤ min scale (max (10^11) a) :=
      le_min (by norm_num [scale]) (le_max_left _ _)
    have hi : min scale (max (10^11) a) ≤ scale := min_le_left _ _
    simp only [Option.map_some,Option.getD_some,Set.mem_Icc]
    constructor
    · apply (show (1:ℝ)/10^9 = (↑(10^11:ℕ) : ℝ)/scale by norm_num [scale]).le.trans
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr lo) (by positivity)
    · exact (div_le_one Price.scale_pos).mpr (Nat.cast_le.mpr hi)

/-- A bounded extension preserves every signed and directional lookup. -/
lemma Live.extend (s : Book) (hf : Realized V f) {z : ℕ → ℝ} (hz : Box z) :
    Live V s (fun i => if i < s.keys.length + 3 then offset s (market V s f) i else z i) f :=
  ⟨hf,fun _ hi => ite_eq_left hi,fun i hi => by rw [ite_eq_right (not_lt.mpr hi)]; exact hz i⟩

lemma Live.box (h : Live V s y f) : Box y := by
  intro i
  rcases lt_or_ge i (s.keys.length + 3) with hi|hi
  · rw [h.eq i hi]
    exact Tangent.log_gap (h.limits i) (reference s i) (by norm_num)
      (by norm_num [Tangent.radius])
  exact h.tail i hi

lemma Live.pos (h : Live V s y f) (i) : 0 < market V s f i :=
  lt_of_lt_of_le (by norm_num) (h.limits i).1

/-- Direct and inverse prices at a positive coordinate use the same anchor. -/
lemma Book.input (s : Book) {x : ℕ → ℝ} (i : ℕ) (hp : 0 < x i) (he : y i = offset s x i) :
    OK y (atVar s.hints i) (x i) ∧ OK y (atInv s.hints i) (x i)⁻¹ := by
  refine ⟨⟨hp.le,fun _ => Tangent.Price.valid_direct hp (by rw [he]; rfl)⟩,
    (inv_pos.mpr hp).le,fun _ => Tangent.Price.valid_inverse hp ?_ (by rw [he]; rfl)⟩
  have h := (reference s i).1
  have hu := (div_le_div_iff₀ (by norm_num : (0:ℝ) < 10^9) Tangent.Price.scale_pos).mp h
  apply Nat.pos_of_ne_zero
  intro hn
  simp only [hn,Nat.cast_zero,zero_mul,one_mul] at hu
  exact not_le.mpr Tangent.Price.scale_pos hu

lemma Live.var (h : Live V s y f) (i : ℕ) (hi : i < s.keys.length + 3 := by omega) :
    OK y (atVar s.hints i) (market V s f i) :=
  (s.input i (h.pos i) (h.eq i hi)).1

lemma Live.inv (h : Live V s y f) (i : ℕ) (hi : i < s.keys.length + 3 := by omega) :
    OK y (atInv s.hints i) (market V s f i)⁻¹ :=
  (s.input i (h.pos i) (h.eq i hi)).2

lemma Live.slot (h : Live V s y f) {k : ℕ} {r : Slot} (hs : s.keys[k]? = some r) :
    OK y (atVar s.hints (k+3)) (amount f r) ∧ OK y (atInv s.hints (k+3)) (amount f r)⁻¹ := by
  have hd : market V s f (k+3) = amount f r := by rw [market,hs]; rfl
  obtain ⟨hk,_⟩ := List.getElem?_eq_some_iff.mp hs
  rw [← hd]
  exact s.input _ (h.pos _) (h.eq _ (Nat.add_lt_add_right hk 3))

end
end Shannon.Adm.Partition
