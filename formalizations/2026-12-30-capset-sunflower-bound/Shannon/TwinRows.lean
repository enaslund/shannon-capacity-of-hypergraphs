module

public import Shannon.ChainPrice

@[expose] public section

/-!
# A pair of insertion rows

At the insertion, either row may vanish on the binary space.
The two rows together must have rank one there. At the other
end of a block we allow a choice of tests on the final rows.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Twin
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r k : ℕ} {g : ℝ}

abbrev Test (E : Type) [AddCommGroup E] [Module F E] := Rows E → Flag E → Prop

def route (P : Test E) : ℕ → Test E
  | 0, A, X => P A X
  | r+1, A, X => ¬hit (A 0) X.2 ∨ (hit (A 0) X.1 ∧ route P r (next A) (cut (A 0) X))

/-- The last cut is allowed to miss the lower space. -/
def late (P : Test E) (A : Rows E) (X : Flag E) := P (next A) (cut (A 0) X)

def steps (Q : Test E) : ℕ → Test E
  | 0, A, X => Q A X
  | r+1, A, X => hit (A 0) X.1 ∧ steps Q r (next A) (cut (A 0) X)

def one (a b : Form E) (X : Flag E) :=
  (¬hit a X.1 ∧ hit b X.1) ∨ (hit a X.1 ∧ ¬hit b X.1)

def insert (Q : Test E) (A : Rows E) (X : Flag E) : Prop :=
  one (A 0) (A 1) X ∧ late Q (next (next A)) (cut (A 1) (cut (A 0) X))

/-- The prefix and the insertion determine which marks can appear.
The last cut affects the credit, independently of this event. -/
def eligible (r : ℕ) := steps (fun A (X : Flag E) => one (A 0) (A 1) X) r

def pick (Q : Test E) (r : ℕ) := steps (insert Q) r

variable {P Q : Test E}

omit [Finite E] in
lemma Below.conflict {C X Y : Flag E} {A : Rows E}
    (h : Chain.Below C X Y) (hc : pick Q (r+1) A C)
    {P' : Test E} (hx : route (late P) r A X) (hy : route (late P') r A Y)
    (ha : ∀ B Z, P B Z → hit (B 0) Z.2)
    (hb : ∀ B Z, P' B Z → hit (B 1) Z.2) : False := by
  induction r generalizing C X Y A with
  | zero =>
    have eq := (h.span ▸ le_sup_left : X.2 ≤ C.1)
    have eq' := (h.span ▸ le_sup_right : Y.2 ≤ C.1)
    have tx : hit (A 1) (X.2 ⊓ (A 0).ker) := ha _ _ hx
    have ty : hit (A 2) (Y.2 ⊓ (A 0).ker) := hb _ _ hy
    rcases hc.2.1 with p|p
    · exact p.1 (tx.mono (inf_le_inf_right _ eq))
    · exact p.2 (ty.mono (inf_le_inf_right _ eq'))
  | succ r ih =>
    change hit (A 0) C.1 ∧ pick Q (r+1) (next A) (cut (A 0) C) at hc
    rw [route] at hx hy
    rcases hx with hx|⟨hx,hx'⟩
    · rcases hy with hy|hy
      · exact hc.1 (by rw [← h.span]; exact sup_le (miss hx) (miss hy))
      · exact hx ((hit.mono hy.1 (h.equal.symm.le)).mono h.left)
    · rcases hy with hy|hy
      · exact hy ((hx.mono h.equal.le).mono h.right)
      · exact ih (h.cut hx) hc.2 hx' hy.2

lemma one.dim {a b : Form E} {X : Flag E} (p : one a b X)
    (h : Module.finrank F X.1 = d+1) :
    Module.finrank F (cut b (cut a X)).1 = d := by
  rcases p with p|p
  · change Module.finrank F ((X.1 ⊓ a.ker) ⊓ b.ker : Space E) = d
    rw [inf_eq_left.mpr (miss p.1)]
    exact rank_cut p.2 h
  · change Module.finrank F ((X.1 ⊓ a.ker) ⊓ b.ker : Space E) = d
    rw [inf_eq_left.mpr (inf_le_left.trans (miss p.2))]
    exact rank_cut p.1 h

lemma one.prob {X : Flag E} (h : Module.finrank F X.1 = d) :
    𝔼 a, 𝔼 b, ind (one a b X) = 2 * dyad d * (1-dyad d) := by
  have eq (a b : Form E) :
      ind (one a b X) = ind (hit a X.1) * ind (¬hit b X.1) +
        ind (¬hit a X.1) * ind (hit b X.1) := by
    by_cases ha : hit a X.1 <;> by_cases hb : hit b X.1 <;> simp [ind,one,ha,hb]
  simp_rw [eq,Finset.expect_add_distrib,← Fintype.expect_mul_expect,prob_hit h,prob_miss h]
  unfold dyad
  ring

def Chance (j : ℕ) (Q : Test E) (p : ℝ) : Prop :=
  ∀ ⦃n⦄, 1 < n → ∀ ⦃X⦄, Module.finrank F (X : Flag E).1 = j →
    𝔼 A : Draw E n, ind (Q (read A) X) = p

lemma Chance.steps {p : ℝ} (H : Chance j Q p) {X : Flag E} (hn : r+1 < n)
    (h : Module.finrank F X.1 = j+r) :
    𝔼 A : Draw E n, ind (Twin.steps Q r (read A) X) = p * (if r=0 then 1 else product (j+1) (r-1)) := by
  induction r generalizing X n with
  | zero => simpa [Twin.steps] using H hn (X := X) h
  | succ r ih =>
    obtain _|n := n
    · omega
    rw [← Nat.add_assoc] at h
    rw [first_row n (fun A => ind (Twin.steps Q (r+1) A X))]
    have eq (a : Form E) :
        (𝔼 B : Draw E n, ind (Twin.steps Q (r+1) (prepend a (read B)) X)) =
        ind (hit a X.1) * (p * (if r=0 then 1 else product (j+1) (r-1))) := by
      change (𝔼 B : Draw E n, ind (hit a X.1 ∧ Twin.steps Q r (read B) (cut a X))) = _
      by_cases ha : hit a X.1
      · simp only [ha,true_and,ih (n := n) (by omega) (X := cut a X) (rank_cut ha h)]
        simp [ind]
      · simp [ind,ha]
    simp_rw [eq,← Finset.expect_mul,prob_hit h]
    cases r with
    | zero => simp [product,dyad]; ring
    | succ r =>
      simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,product]
      rw [show j+1+r+1 = j+(r+1)+1 by omega]
      unfold dyad
      ring

lemma eligible_prob {X : Flag E} (hn : r+4 < n)
    (h : Module.finrank F X.1 = j+2+r) :
    𝔼 A : Draw E n, ind (eligible r (read A) X) = 2*dyad (j+2) * product (j+2) r := by
  induction r generalizing X n with
  | zero =>
    obtain _|_|n := n
    · omega
    · omega
    rw [first_row _ (fun A => ind (eligible 0 A X))]
    have ee (a : Form E) := first_row n (fun B => ind (eligible 0 (prepend a B) X))
    simp_rw [ee]
    change (𝔼 a, 𝔼 b, 𝔼 _ : Draw E n, ind (one a b X)) = _
    simp only [Fintype.expect_const,one.prob h,product]
  | succ r ih =>
    obtain _|n := n
    · omega
    rw [← Nat.add_assoc] at h
    rw [first_row n (fun A => ind (eligible (r+1) A X))]
    have eq (a : Form E) :
        (𝔼 B : Draw E n, ind (eligible (r+1) (prepend a (read B)) X)) =
        ind (hit a X.1) * (2*dyad (j+2) * product (j+2) r) := by
      change (𝔼 B : Draw E n, ind (hit a X.1 ∧ eligible r (read B) (cut a X))) = _
      by_cases ha : hit a X.1
      · simp only [ha,true_and,ih (n := n) (by omega) (X := cut a X) (rank_cut ha h)]
        simp [ind]
      · simp [ind,ha]
    simp_rw [eq,← Finset.expect_mul,prob_hit h]
    rw [product.eq_2 (j+2) r]
    unfold dyad
    ring

omit [Finite E] in
lemma eligible_of_pick {X : Flag E} {A : Rows E} (p : pick Q r A X) : eligible r A X := by
  induction r generalizing X A with
  | zero => exact p.1
  | succ r ih => exact ⟨p.1,ih p.2⟩

end Shannon.Layer.Active.Chain.Twin
