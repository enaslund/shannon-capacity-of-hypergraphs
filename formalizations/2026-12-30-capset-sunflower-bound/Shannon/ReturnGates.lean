module

public import Shannon.ReturnSpace

@[expose] public section

/-!
# The positive roles of a returning flag
-/

noncomputable section
namespace Shannon.Layer.Active.Return
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}


variable {a b r : Form E} {K J N : Space E} {X Y : Flag E} {χ : Space E → Prop}

def Ride (r a b : Form E) (K : Space E) : Prop :=
  hit a (K ⊓ r.ker) ∧ hit b (K ⊓ a.ker)

omit [Finite E] in
lemma Ride.active (p : Ride r a b K) : hit (a+b) K :=
  gate.active (X := (K,K)) (i := 1) (show Full a b (K,K) from ⟨p.1.mono inf_le_left,p.2⟩)

lemma Ride.seen (p : Ride r a b K) (u : Dims d X) (h : X.1 ≤ K)
    (dk : Module.finrank F K = d+1) : ¬Core a b X :=
  fun g => (Return.seen h u.2.1 dk (p.1.mono inf_le_left) p.2).elim g.1 g.2.1

omit [Finite E] in
lemma Ride.join (p : Ride r a b K) (u : X.1 ≤ X.2) (e : X.1 = K ⊓ r.ker) :
    ¬Core a b X ∧ (Arm a b χ X → High a b X) :=
  ⟨fun g => g.1 (e.symm ▸ p.1),fun f => f.resolve_right fun l =>
    l.1 ((show hit a X.1 from e.symm ▸ p.1).mono u)⟩

omit [Finite E] in
lemma Side.arm (p : Side r K X Y)
    (ha : Ride r a b K) (fx : Arm a b χ X) (fy : Arm a b χ Y) :
    High a b X ∧ High a b Y := by
  have e : K ⊓ r.ker ≤ Y.2 := by rw [p.top]; exact inf_le_inf_right _ le_sup_right
  have h := fy.resolve_right (fun l => l.1 (ha.1.mono e))
  exact ⟨fx.resolve_right (fun l => l.1 (h.1.mono (p.floor ▸ inf_le_left))),h⟩

lemma Side.core (p : Side r K X Y) (u : Dims d X) (dk : Module.finrank F K = d+1)
    (ha : Ride r a b K) (hx : hit (a+b) X.2) (g : Core a b Y) :
    ¬ hit a X.2 ∧ hit b X.1 ∧ Y.1 = X.2 ⊓ b.ker := by
  have f := seen p.sub u.2.1 dk (ha.1.mono inf_le_left) ha.2
  have flat' {c : Form E} (q : hit c X.2) (hc : ¬hit c Y.1) : X.2 ⊓ c.ker = Y.1 :=
    flat (by rw [p.floor]; exact inf_le_left)
      (by rw [p.floor,rank_cut p.alive u.2.2]) u.2.2 q hc
  have no : ¬hit a X.2 := by
    intro ax
    have ea := flat' ax g.1
    have bx : ¬hit b X.2 := by
      intro bx
      exact hx (miss (orth ax (by rw [ea]; exact g.2.1) bx))
    have hax := f.resolve_right (fun x => bx (x.mono u.1))
    have hroot : hit r X.1 := fun e =>
      g.1 (hax.mono (p.floor.symm ▸ le_inf u.1 e))
    have bz : K ⊓ b.ker = X.1 :=
      flat p.sub u.2.1 dk (ha.2.mono inf_le_left) (fun z => bx (z.mono u.1))
    have x : ¬hit a ((K ⊓ r.ker) ⊓ b.ker) := by
      rw [inf_right_comm,bz]
      exact fun m => g.1 (m.mono (by rw [p.floor]; exact inf_le_inf_right _ u.1))
    have y : hit b (K ⊓ r.ker) := by
      by_contra z
      exact x (by rw [inf_eq_left.mpr (miss z)]; exact ha.1)
    have z := orth y x ha.1
    rw [add_comm] at z
    apply g.2.2
    rw [p.top,cut_join (hroot.mono (le_inf u.1 p.sub)),← p.floor]
    exact sup_le (miss (add_miss g.1 g.2.1)) (miss z)
  have hb := f.resolve_left (fun x => no (x.mono u.1))
  exact ⟨no,hb,(flat' (hb.mono u.1) g.2.1).symm⟩

end Shannon.Layer.Active.Return
