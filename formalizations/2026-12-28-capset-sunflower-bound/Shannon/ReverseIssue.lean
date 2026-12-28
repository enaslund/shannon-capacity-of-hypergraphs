module

public import Shannon.ReversePrice

@[expose] public section

/-!
# Collecting uses of a form

A row of the program writes several prices. Subsequent instructions may
use each of them repeatedly through a single numbered reference. We
assign temporary log displacements to the row and deduct its total
multiplicities once, at the corresponding defining expressions.
-/

namespace Shannon.Reverse

def Price.store (p : Price) (i k : ℕ) : Price := ⟨p.ref,fun n w => w.use i k n⟩

def Price.collect (p : Price) (k : ℕ) (d : Demand) (w : Ledger) :=
  let n := due d k
  if n = 0 ∨ p.ref = 0 then w else p.send n w

def AgreesAt (i : ℕ) (y z : ℕ → ℝ) := ∀ k, k < 16 → row z i k = row y i k

abbrev Charge := Demand → Ledger → Ledger

def Meter (y : ℕ → ℝ) (i a b : ℕ) (P : (ℕ → ℝ) → Prop) (f : Charge) : Prop :=
  ∃ r : ℕ → ℝ,
    (∀ z, (∀ k, k ∈ Finset.Ico a b → row z i k = r k) → P z) ∧
    ∀ d w, (f d w).value y ≤ w.value y +
      ∑ k ∈ Finset.Ico a b, (due d k:ℝ)*r k

namespace Meter

variable {y : ℕ → ℝ} {i a b c : ℕ} {P Q : (ℕ → ℝ) → Prop} {f g : Charge}

lemma map (h : Meter y i a b P f) (l : ∀ z, P z → Q z) :
    Meter y i a b Q f := by
  obtain ⟨r,p,k⟩ := h
  exact ⟨r,fun z e => l z (p z e),k⟩

lemma join (h : Meter y i a b P f) (k : Meter y i b c Q g)
    (h₁ : a ≤ b := by omega) (h₂ : b ≤ c := by omega) :
    Meter y i a c (fun z => P z ∧ Q z) (fun d w => f d (g d w)) := by
  obtain ⟨r,h,p⟩ := h
  obtain ⟨s,k,q⟩ := k
  let t := fun j => if j < b then r j else s j
  refine ⟨t,fun z hz => ⟨h z ?_,k z ?_⟩,fun d w => ?_⟩
  · intro j hj
    obtain ⟨u,v⟩ := Finset.mem_Ico.mp hj
    exact (hz j (Finset.mem_Ico.mpr ⟨u,v.trans_le h₂⟩)).trans (ite_eq_left v)
  · intro j hj
    obtain ⟨u,v⟩ := Finset.mem_Ico.mp hj
    exact (hz j (Finset.mem_Ico.mpr ⟨h₁.trans u,v⟩)).trans (ite_eq_right (not_lt.mpr u))
  · rw [← Finset.sum_Ico_consecutive _ h₁ h₂,add_comm (∑ k ∈ Finset.Ico a b, _),
      ← add_assoc]
    refine (p d (g d w)).trans (add_le_add ((q d w).trans_eq ?_) ?_)
    · refine congrArg₂ (·+·) rfl (Finset.sum_congr rfl fun j hj => ?_)
      rw [show t j = s j from ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hj).1)]
    · exact Eq.le (Finset.sum_congr rfl fun j hj => by
        rw [show t j = r j from ite_eq_left (Finset.mem_Ico.mp hj).2])

lemma empty : Meter y i a b (fun _ => True) (fun _ w => w) := by
  exact ⟨fun _ => 0,fun _ _ => trivial,by simp⟩

lemma close (h : Meter y i 0 b P f) (hi : i < 2^16) (hb : b ≤ 16 := by decide) :
    ∃ z, Agrees y z ∧
      (∀ j, j ≠ i → AgreesAt j z y) ∧
      (∀ z', AgreesAt i z z' → P z') ∧
      ∀ w : Ledger, (f (w.fetch i) (w.remove i)).value y ≤ w.value z := by
  have u : Meter y i 0 16 (fun z => P z ∧ True) f :=
    h.join (empty (b := 16)) (Nat.zero_le _) hb
  obtain ⟨r,p,s⟩ := u
  refine ⟨update y i r,update_agrees y i r,fun j hj k hk =>
    (update_other y i r hj k hk).symm,fun z hz => (p z ?_).1,fun w => ?_⟩
  · intro k hk
    have hk' := (Finset.mem_Ico.mp hk).2
    exact (hz k hk').trans (update_same y i r k hk')
  · rw [← Ledger.value_transfer w y r hi]
    specialize s (w.fetch i) (w.remove i)
    rw [Nat.Ico_zero_eq_range] at s
    exact s

end Meter

lemma Price.meter {y : ℕ → ℝ} {p : Price} {u : ℝ}
    (h : 0 < p.ref → Valid y p u) {i k : ℕ} (hi : i < 2^16) (hk : k < 16) :
    Meter y i k (k+1) (fun z => 0 < (p.store i k).ref → Valid z (p.store i k) u)
      (p.collect k) := by
  by_cases hp : p.ref = 0
  · exact ⟨fun _ => 0,by simp [store,hp],by simp [collect,hp]⟩
  have hv := h (Nat.pos_of_ne_zero hp)
  refine ⟨fun _ => p.shift u,fun z hz _ => ⟨hv.1,fun _ n w => ?_⟩,fun d w => ?_⟩
  · change (w.use i k n).value z ≤ w.value z + n*p.shift u
    rw [Ledger.value_use w z hi hk,hz k (by simp)]
  · simp only [Finset.sum_Ico_succ_top le_rfl,Finset.Ico_self,Finset.sum_empty,zero_add]
    by_cases hn : due d k = 0
    · simp [collect,hn]
    · simpa [collect,hp,hn] using hv.2 (Nat.pos_of_ne_zero hp) (due d k) w

end Shannon.Reverse
