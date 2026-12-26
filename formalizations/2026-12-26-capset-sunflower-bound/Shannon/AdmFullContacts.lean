module

public import Shannon.AdmProgram
public import Shannon.AdmWeights

@[expose] public section

/-!
# Ordinary contacts for the signed program

Each occurrence of a frequency has its own slots in the numerical
calculation. We check the frequency and the coordinate of each slot
before using it. Equal frequencies can thus share the same mathematical
contact even when their numerical anchors are different.

A contact can lie on the boundary of the positive orthant. In an auxiliary
factor or a test we mix it with a small multiple of the unit input to make
all coordinates positive. The arithmetic discards the positive addition
and charges the full loss from scaling down the original input.
-/

namespace Shannon.Adm.Full

open Tensor AdmCircuit Program

structure Ref where
  p : Frequency
  off : ℕ

def ref (i : ℕ) : Ref :=
  ⟨frequencies[i]?.getD ⟨0,0,0⟩, ((frequencies.take i).flatMap Frequency.slots).length⟩

def Ref.ordinary (r : Ref) : Prop :=
  0 < r.p.total ∧ r.p.a ≠ 0 ∧
  slots[r.off]? = some (r.p,0) ∧ slots[r.off+1]? = some (r.p,1) ∧
  (r.p.c = 0 ∨ r.p.c = r.p.b ∨ slots[r.off+2]? = some (r.p,2))

def Ref.directional (r : Ref) : Prop :=
  0 < r.p.total ∧ r.p.a = 0 ∧
  slots[r.off]? = some (r.p,1) ∧ slots[r.off+1]? = some (r.p,2)

instance (r : Ref) : Decidable r.ordinary := by unfold Ref.ordinary; infer_instance
instance (r : Ref) : Decidable r.directional := by unfold Ref.directional; infer_instance

variable {V : Global adm} {f : Family} {y : ℕ → ℝ}

lemma var_ok (hf : Realized V f) (x : Hint) (i : ℕ) :
    Valid (costs (weights V f)) (atVar x i) (weights V f i) :=
  input (weights_box V hf) _ i false

lemma inv_ok (hf : Realized V f) (x : Hint) (i : ℕ) :
    Valid (costs (weights V f)) (atInv x i) (weights V f i)⁻¹ :=
  input (weights_box V hf) _ i true

lemma slot_ok (hf : Realized V f) (x : Hint) {k : ℕ} {s : Slot} (hs : slots[k]? = some s) :
    Valid (costs (weights V f)) (atVar x (k+3)) (amount f s) ∧
    Valid (costs (weights V f)) (atInv x (k+3)) (amount f s)⁻¹ := by
  have hd : weights V f (k+3) = amount f s := by rw [weights,hs]; rfl
  rw [← hd]
  exact ⟨var_ok hf x _,inv_ok hf x _⟩

def coeff (x : Hint) (p : Frequency) (i : Fin 3) (k : ℕ) :=
  prod (frac (p.raw i) p.total) (atInv x (k+3))

lemma ordinary_slot (hf : Realized V f) (x : Hint) {p : Frequency}
    (ht : 0 < p.total) (hp : p.a ≠ 0) {k : ℕ} {i : Fin 3}
    (hs : slots[k]? = some (p,i)) :
    Valid (costs (weights V f)) (atVar x (k+3)) (f p i) ∧
    Valid (costs (weights V f)) (coeff x p i k) (p.prob i / f p i) := by
  obtain ⟨ha,hb⟩ := slot_ok hf x hs
  simp only [amount,hp,↓reduceIte] at ha hb
  refine ⟨ha,?_⟩
  rw [div_eq_mul_inv]
  exact (frac_ok ht).prod hb

def point (x : Hint) (r : Ref) : Tr Term :=
  ⟨atVar x (r.off+3),atVar x (r.off+1+3),
    if r.p.c = 0 then zero else if r.p.c = r.p.b then atVar x (r.off+1+3)
    else atVar x (r.off+2+3)⟩

def form (x : Hint) (r : Ref) : Tr Term :=
  ⟨coeff x r.p 0 r.off,coeff x r.p 1 (r.off+1),
    if r.p.c = 0 then zero else if r.p.c = r.p.b then coeff x r.p 1 (r.off+1)
    else coeff x r.p 2 (r.off+2)⟩

noncomputable def triple (x : Fin 3 → ℝ) : Tr ℝ := ⟨x 0,x 1,x 2⟩

lemma ordinary_tracks (hf : Realized V f) (x : Hint) {r : Ref} (hr : r.ordinary) :
    Tracks (weights V f) (point x r) (triple (f r.p)) ∧
    Tracks (weights V f) (form x r) (triple (fun i => r.p.prob i / f r.p i)) := by
  obtain ⟨ht,hp,h₁,h₂,h₃⟩ := hr
  have hc := hf r.p ht
  simp only [IsContact,hp,↓reduceIte] at hc
  obtain ⟨u₁,v₁⟩ := ordinary_slot hf x ht hp h₁
  obtain ⟨u₂,v₂⟩ := ordinary_slot hf x ht hp h₂
  suffices h :
      Valid (costs (weights V f)) (point x r).c (f r.p 2) ∧
      Valid (costs (weights V f)) (form x r).c (r.p.prob 2 / f r.p 2) from
    ⟨⟨u₁,u₂,h.1⟩,⟨v₁,v₂,h.2⟩⟩
  by_cases hz : r.p.c = 0
  · have hpz : r.p.prob 2 = 0 := by simp [Frequency.prob,Frequency.raw,hz]
    simp only [point,form,hz,↓reduceIte,hc.1.zero 2 hpz,hpz,zero_div]
    exact ⟨Cube.zero_valid,Cube.zero_valid⟩
  by_cases he : r.p.c = r.p.b
  · have heq : r.p.prob 2 = r.p.prob 1 := by simp [Frequency.prob,Frequency.raw,he]
    simp only [point,form,ite_eq_right hz,ite_eq_left he,← hc.2 he.symm,heq]
    exact ⟨u₂,v₂⟩
  · simp only [point,form,ite_eq_right hz,ite_eq_right he]
    exact ordinary_slot hf x ht hp ((h₃.resolve_left hz).resolve_left he)

lemma contact_lower {p : Frequency} {z : Fin 3 → ℝ}
    (h : Contact (Target.signed.price V) p.prob z) :
    Lower V (triple fun i => p.prob i / z i) := by
  intro a b c ha hb hc
  have hc' := h.support ![a,b,c] (by intro i; fin_cases i <;> simp [ha.le,hb.le,hc.le])
  simpa [triple,A,Fin.sum_univ_succ,div_mul_eq_mul_div,add_assoc] using hc'

lemma form_ok (hf : Realized V f) (x : Hint) {r : Ref} (hr : r.ordinary) :
    Supports V (weights V f) (form x r) := by
  have hc := hf r.p hr.1
  simp only [IsContact,hr.2.1,↓reduceIte] at hc
  exact ⟨_,(ordinary_tracks hf x hr).2, contact_lower hc.1⟩

def denom := 2^128
def inward (t : Tr Term) : Tr Term := Cube.mul₃ (frac (denom-1) denom) t

lemma inward_ok {t : Tr Term} {p : Tr ℝ} (ht : Tracks y t p)
    (hp : A V p.a p.b p.c ≤ 1) : Input V y (inward t) := by
  have hs := frac_ok (y := y) (m := denom-1) (d := denom) (by decide)
  let r := ((denom-1 : ℕ) : ℝ) / denom
  let e := (1-r)/2
  have hr : 0 ≤ r := by unfold r; positivity
  have he : 0 < e := by norm_num [e,r,denom]
  obtain ⟨ha,hb,hc⟩ := ht
  have ha' := ha.1
  have hb' := hb.1
  have hc' := hc.1
  refine ⟨⟨r*p.a+e,r*p.b+e,r*p.c+e⟩,⟨(hs.prod ha).weaken (le_add_of_nonneg_right he.le),
    (hs.prod hb).weaken (le_add_of_nonneg_right he.le),
    (hs.prod hc).weaken (le_add_of_nonneg_right he.le)⟩,
    by positivity,by positivity,by positivity,?_⟩
  change A V (r*p.a+e) (r*p.b+e) (r*p.c+e) ≤ 1
  have hm : A V (r*p.a+e) (r*p.b+e) (r*p.c+e) ≤
      r*A V p.a p.b p.c + e*A V 1 1 1 := by
    apply Target.signed.mix V _ _ hr he.le
    · intro i
      fin_cases i <;> simp
    · intro i
      fin_cases i <;> assumption
    · intro i
      fin_cases i <;> norm_num
  refine hm.trans ((add_le_add (mul_le_mul_of_nonneg_left hp hr)
    (mul_le_mul_of_nonneg_left (A_total V) he.le)).trans ?_)
  unfold e
  linarith

lemma point_ok (hf : Realized V f) (x : Hint) {r : Ref} (hr : r.ordinary) :
    Input V (weights V f) (inward (point x r)) := by
  have hc := hf r.p hr.1
  simp only [IsContact,hr.2.1,↓reduceIte] at hc
  refine inward_ok (ordinary_tracks hf x hr).1 ?_
  have he : ![f r.p 0,f r.p 1,f r.p 2] = f r.p := by
    funext i
    fin_cases i <;> rfl
  simp only [triple,A,he,hc.1.unit,le_refl]


lemma swap_input {t : Tr Term} (h : Input V y t) : Input V y t.swap := by
  obtain ⟨p,⟨a,b,c⟩,ha,hb,hc,hp⟩ := h
  exact ⟨p.swap,⟨a,c,b⟩,ha,hc,hb,(A_swap V p.a p.c p.b).trans_le hp⟩

lemma choose_input {t : Tr Term} (h : Input V y t) (i : ℕ) : Input V y (choose t i) := by
  unfold choose
  split
  · exact swap_input h
  · exact h

lemma unit_input (hf : Realized V f) (x : Hint) : Input V (weights V f) (onUnit x) := by
  have hu : 0 < capacity (Ak 2) := by linarith [baseline]
  have h := var_ok hf x 2
  exact ⟨⟨_,_,_⟩,⟨h,h,h⟩,upper_unit V hu le_rfl⟩

lemma basic_ok (hf : Realized V f) (x : Hint) : Supports V (weights V f) (basic x) :=
  ⟨⟨1,lam V,0⟩,⟨one_ok,var_ok hf x 0,Cube.zero_valid⟩,lower_unit V⟩

lemma endpoint_ok (hf : Realized V f) (x : Hint) : Supports V (weights V f) (onEnd x) := by
  have hl : Valid (costs (weights V f)) (atInv x 0) (lam V)⁻¹ := inv_ok hf x 0
  have half := frac_ok (y := weights V f) (m := 1) (d := 2) (by decide)
  norm_num at half
  refine ⟨_,?_,lower_end V⟩
  have he : 1/(2*lam V) = 1/2*(lam V)⁻¹ := by ring
  rw [he]
  exact ⟨half.prod hl,half,half⟩

/-- Zero chooses the unit. Indices 2j+1 and 2j+2 choose contact j with
its given orientation and with its positive arms exchanged. -/
def auxiliary (x : Hint) : ℕ → Tr Term
  | 0 => onUnit x
  | n+1 =>
    let r := ref (n/2)
    if r.ordinary then choose (inward (point x r)) n else onUnit x

lemma auxiliary_ok (hf : Realized V f) (x : Hint) (j : ℕ) :
    Input V (weights V f) (auxiliary x j) := by
  cases j with
  | zero => exact unit_input hf x
  | succ n =>
    rw [auxiliary]
    split
    next h => exact choose_input (point_ok hf x h) n
    next => exact unit_input hf x

end Shannon.Adm.Full
