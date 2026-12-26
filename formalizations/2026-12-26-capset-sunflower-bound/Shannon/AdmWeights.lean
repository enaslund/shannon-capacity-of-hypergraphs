module

public import Shannon.AdmDirection

@[expose] public section

/-!
# Simultaneous admissible and directional contacts

A frequency with first coordinate zero is a prescription for the
directional derivative. The two remaining coordinates then have
an extra factor of two in their stored denominators.
-/
namespace Shannon.AdmCircuit
open Tensor Adm
open Target (signed)

structure Frequency where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

def frequencies : List Frequency :=
  ((include_str "../data/A2.fine.freq").splitOn "\n").map fun s =>
    match s.splitOn " " with
    | [a,b,c] => ⟨a.toNat?.getD 0,b.toNat?.getD 0,c.toNat?.getD 0⟩
    | _ => ⟨0,0,0⟩

abbrev Slot := Frequency × Fin 3

def Frequency.total (p : Frequency) := p.a + p.b + p.c
def Frequency.raw (p : Frequency) : Fin 3 → ℕ := ![p.a,p.b,p.c]
def Frequency.slots (p : Frequency) : List Slot :=
  if p.a = 0 then [(p,1),(p,2)] else
  if p.c = 0 ∨ p.c = p.b then [(p,0),(p,1)] else [(p,0),(p,1),(p,2)]

/-- A slot must have positive prescribed frequency and refer to a
noncentral coordinate for a directional contact. The interpreter also
checks the identity of each slot it reads. -/
def usable (s : Slot) : Prop :=
  0 < s.1.total ∧ 0 < s.1.raw s.2 ∧ (s.1.a = 0 → s.2 ≠ 0)

instance (s : Slot) : Decidable (usable s) := by unfold usable; infer_instance

def slots := (frequencies.flatMap Frequency.slots).filter (fun s => decide (usable s))

def fraction (s : Slot) : ℕ × ℕ :=
  (s.1.raw s.2, if s.1.a = 0 then 2*s.1.total else s.1.total)

def floorsAt (n d : ℕ) := [(1,2),(1,2),(d,n)] ++ slots.map fraction

theorem slot_valid : ∀ s ∈ slots, 0 < s.1.total ∧ 0 < s.1.raw s.2 ∧
    (s.1.a = 0 → s.2 ≠ 0) := by
  intro s hs
  exact of_decide_eq_true (List.mem_filter.mp hs).2

noncomputable section
variable (V : Global adm)

def Frequency.prob (p : Frequency) (i : Fin 3) : ℝ := (p.raw i : ℝ) / p.total

def IsContact (p : Frequency) (x : Fin 3 → ℝ) : Prop :=
  if p.a = 0 then
    x 0 = 0 ∧ Contact (direction V) ![p.prob 1,p.prob 2] ![x 1,x 2]
  else
    Contact (signed.price V) p.prob x ∧ (p.b = p.c → x 1 = x 2)

abbrev Family := Frequency → Fin 3 → ℝ

def Realized (f : Family) : Prop :=
  ∀ p, 0 < p.total → IsContact V p (f p)

private lemma tied {x : Fin 3 → ℝ} {p : Frequency}
    (h : Contact (signed.price V) p.prob x) (he : p.b = p.c)
    (h0 : 0 < p.prob 0) (hp : ∀ i, 0 ≤ p.prob i) (hs : ∑ i, p.prob i = 1) :
    x 1 = x 2 := by
  have heq : p.prob 1 = p.prob 2 := by simp [Frequency.prob,Frequency.raw,he]
  rcases (hp 1).eq_or_lt with h1|h1
  · rw [h.zero 1 h1.symm,h.zero 2 (h1.trans heq).symm]
  have ha := h0.trans_le (h.le 0)
  have hb := h1.trans_le (h.le 1)
  have hc := (h1.trans_eq heq).trans_le (h.le 2)
  have hu : A V (x 0) (x 1) (x 2) = 1 := by
    rw [A,show ![x 0,x 1,x 2] = x by funext i; fin_cases i <;> rfl,h.unit]
  have hh := h.support ![x 0,x 2,x 1] (by
    intro i
    fin_cases i <;> simp [ha.le,hb.le,hc.le])
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hh hs
  change p.prob 0 * x 0 / x 0 + (p.prob 1 * x 2 / x 1 + p.prob 2 * x 1 / x 2)
    ≤ A V (x 0) (x 2) (x 1) at hh
  change p.prob 0 + (p.prob 1 + p.prob 2) = 1 at hs
  rw [← heq] at hh hs
  rw [A_swap,hu,mul_div_cancel_right₀ _ ha.ne'] at hh
  field_simp at hh
  have hsq : p.prob 1*(x 1-x 2)^2 ≤ 0 := by
    linarith only [hh,congrArg (fun t => t*x 1*x 2) hs]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hsq h1) (sq_nonneg _)))

lemma contact_family : ∃ f, Realized V f := by
  have obtain_one (p : Frequency) : ∃ x, 0 < p.total → IsContact V p x := by
    by_cases h : 0 < p.total
    · have h' : (0:ℝ) < p.total := by exact_mod_cast h
      have hp (i) : 0 ≤ p.prob i := by unfold Frequency.prob; positivity
      have hs : ∑ i, p.prob i = 1 := by
        rw [show (∑ i, p.prob i) = (p.total:ℝ) / p.total by
          simp [Frequency.prob,Frequency.raw,Frequency.total,Fin.sum_univ_succ,add_div,add_assoc]]
        exact div_self h'.ne'
      by_cases he : p.a = 0
      · have he' : p.prob 0 = 0 := by simp [Frequency.prob,Frequency.raw,he]
        obtain ⟨z,hz⟩ := (direction_laws V).exists_contact (p := ![p.prob 1,p.prob 2])
          (by intro i; fin_cases i <;> simp [hp])
          (by simpa [Fin.sum_univ_succ,he'] using hs)
        refine ⟨![0,z 0,z 1],fun _ => ?_⟩
        simp only [IsContact,he,↓reduceIte]
        have e : ![z 0,z 1] = z := by funext i; fin_cases i <;> rfl
        exact ⟨rfl,show Contact _ _ ![z 0,z 1] from e.symm ▸ hz⟩
      · obtain ⟨x,hx⟩ := (price_laws V).exists_contact hp hs
        refine ⟨x,fun _ => ?_⟩
        simp only [IsContact,he,↓reduceIte]
        exact ⟨hx,fun hbc => tied V hx hbc
          (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)) h') hp hs⟩
    · exact ⟨0,fun ha => False.elim (h ha)⟩
  choose f hf using obtain_one
  exact ⟨f,hf⟩


def amount (f : Family) (s : Slot) :=
  if s.1.a = 0 then f s.1 s.2 / 2 else f s.1 s.2

lemma slot_range {f : Family} (hf : Realized V f) (s : Slot) (hs : s ∈ slots) :
    amount f s ∈ Set.Ioc (0:ℝ) 1 ∧
      ((fraction s).1 : ℝ) / (fraction s).2 ≤ amount f s := by
  obtain ⟨p,i⟩ := s
  obtain ⟨ht,hp,hi⟩ := slot_valid _ hs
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
      (signed.lower V (f p) i).trans hx.1.unit.le⟩,hx.1.le i⟩

def weights (f : Family) : ℕ → ℝ
  | 0 => lam V
  | 1 => nu V
  | 2 => (capacity (Ak 2))⁻¹
  | i+3 => (slots[i]?.map (amount f)).getD 1

theorem weights_box {f : Family} (hf : Realized V f) (i : ℕ) :
    weights V f i ∈ Set.Ioc (0:ℝ) 1 := by
  match i with
  | 0 => exact ⟨lam_pos V,(endpointLaws V).slope_upper⟩
  | 1 => exact ⟨nu_pos V,show nu V ≤ 1 by linarith [nu_upper V,capacity_Ak_le_two 2]⟩
  | 2 =>
    have h : 1 ≤ capacity (Ak 2) := by linarith [baseline]
    exact ⟨inv_pos.mpr (zero_lt_one.trans_le h),inv_le_one_of_one_le₀ h⟩
  | i+3 =>
    rw [weights]
    cases he : slots[i]? with
    | none => exact ⟨zero_lt_one,le_rfl⟩
    | some s => exact (slot_range V hf s (List.mem_of_getElem? he)).1

def floors := floorsAt 239948504469 125000000000

theorem weights_floor_at {a b : ℕ} {f : Family} (hf : Realized V f)
    (i n d : ℕ) (hi : i ≠ 2) (he : (floorsAt a b)[i]? = some (n,d)) :
    (n:ℝ)/d ≤ weights V f i := by
  have h : 1/2 ≤ lam V := (endpointLaws V).slope_lower
  match i with
  | 0 =>
    change some (1,2) = some (n,d) at he
    cases he
    simpa [weights] using h
  | 1 =>
    change some (1,2) = some (n,d) at he
    cases he
    simpa [weights] using h.trans (lam_le V)
  | 2 => exact False.elim (hi rfl)
  | i+3 =>
    change (slots.map fraction)[i]? = some (n,d) at he
    rw [List.getElem?_map] at he
    rw [weights]
    cases hs : slots[i]? with
    | none => simp [hs] at he
    | some s =>
      rw [hs,Option.map_some,Option.some.injEq] at he
      have hb := (slot_range V hf s (List.mem_of_getElem? hs)).2
      rw [he] at hb
      exact hb

theorem weights_floor {f : Family} (hf : Realized V f)
    (i n d : ℕ) (hi : i ≠ 2) (he : floors[i]? = some (n,d)) :
    (n:ℝ)/d ≤ weights V f i :=
  weights_floor_at V hf i n d hi he
end
end Shannon.AdmCircuit

