module

public import Shannon.CrossPrice

@[expose] public section

/-!
# The same two insertion tests on a larger space
-/

noncomputable section
namespace Shannon.Layer.Active.Chain.Cross
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false


open Twin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y z : Word ι}
attribute [local instance high] choiceEq
variable {V : Global cap} {a : Fin 3} {j k n r : ℕ}


variable {E : Type} [AddCommGroup E] [Module F E] {A : Rows E} {C X Y : Flag E}

/-- Allow a redundant row anywhere in the common prefix. -/
def shadow : ℕ → Test E
  | 0,A,X => ¬hit (A 0) X.1 ∨ ¬hit (A 1) X.1
  | r+1,A,X => shadow r (next A) (cut (A 0) X)

def qualify (r : ℕ) := steps (fun A (X : Flag E) => Twin.one (A 0) (A 1) X) r

def upper (X : Flag E) : Flag E := (X.2,X.2)

lemma shadow.down (h : shadow r A X) (e : Y.1 ≤ X.1) : shadow r A Y := by
  induction r generalizing X Y A with
  | zero =>
    rw [shadow] at *
    exact h.imp (fun b y => b (y.mono e)) (fun b y => b (y.mono e))
  | succ r ih => exact ih h (inf_le_inf_right _ e)

lemma shadow.pick {Q : Test E} (h : Twin.pick Q r A X) : shadow r A X := by
  induction r generalizing X A with
  | zero =>
    rw [shadow]
    exact h.1.imp And.left And.right
  | succ r ih => exact ih h.2

lemma qualify.missed (h : qualify r A X) : shadow r A X := by
  induction r generalizing X A with
  | zero =>
    rw [shadow]
    exact (show Twin.one (A 0) (A 1) X from h).imp And.left And.right
  | succ r ih => exact ih h.2

private lemma extend {a b : Form E} {L U : Space E} (e : L ≤ U)
    (ha : hit a L) (hb : ¬hit b L) (hu : ¬hit b (U ⊓ a.ker)) : ¬hit b U := by
  obtain ⟨x,hx,ex⟩ := hit_iff.mp ha
  intro h
  obtain ⟨y,hy,ey⟩ := hit_iff.mp h
  have hz : y+a y • x ∈ U ⊓ a.ker :=
    ⟨U.add_mem hy (U.smul_mem _ (e hx)),by
      change a (y+a y • x) = 0
      rw [map_add,map_smul,ex,smul_eq_mul,mul_one,double]⟩
  have f : b (y+a y • x) = 0 := miss hu hz
  rw [map_add,map_smul,show b x = 0 from miss hb hx,smul_zero,add_zero] at f
  exact zero_ne_one (f.symm.trans ey)

lemma qualify.neighbor {P : Test E} (h : qualify r A X) (e : X.1 = Y.1)
    (p : Y.1 ≤ Y.2) (u : route P (r+2) A Y) : shadow r A (upper Y) := by
  induction r generalizing A X Y with
  | zero =>
    have q : Twin.one (A 0) (A 1) X := h
    rw [shadow]
    rw [route] at u
    rcases u with t|⟨t,u⟩
    · exact .inl t
    rw [route] at u
    have r : ¬hit (A 1) Y.1 := by
      rw [← e]
      exact (q.resolve_left fun b => b.1 (e.symm ▸ t)).2
    exact .inr (extend p t r (u.resolve_right (fun b => r (b.1.mono inf_le_left))))
  | succ r ih =>
    rw [route] at u
    have a : hit (A 0) Y.1 := e ▸ h.1
    exact ih (Y := cut (A 0) Y) h.2 (congrArg (· ⊓ (A 0).ker) e) (inf_le_inf_right _ p)
      (u.resolve_left (fun v => v (a.mono p))).2

variable [Finite E]

lemma shadow.prob {d : ℕ} (h : d+r ≤ Module.finrank F X.1) (hn : r+1 < n) :
    (𝔼 A : Draw E n, ind (shadow r (read A) X)) ≤ 2*(1/2^d) := by
  induction r generalizing X n with
  | zero =>
    have e : (𝔼 a : Form E, ind (¬hit a X.1)) ≤ 1/2^d := by
      rw [prob_miss (rfl : Module.finrank F X.1 = _)]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
    have a := (mean_one hn (by decide : 0 ≤ 1) (fun a => ind (¬hit a X.1))).le.trans e
    have b := (mean_one hn (by decide : 1 ≤ 1) (fun a => ind (¬hit a X.1))).le.trans e
    have f := add_le_add a b
    rw [← Finset.expect_add_distrib] at f
    refine (mean_le ?_).trans (f.trans (by linarith))
    intro A
    by_cases p : hit (read A 0) X.1 <;> by_cases q : hit (read A 1) X.1 <;>
      norm_num [shadow,ind,p,q]
  | succ r ih =>
    obtain _|n := n
    · omega
    rw [first_row n (fun A => ind (shadow (r+1) A X)),
      ← Fintype.expect_const (ι := Form E) (2*(1/2^d):ℝ)]
    apply mean_le
    intro a
    refine ih (X := cut a X) ?_ (by omega : r+1 < n)
    change d+r ≤ Module.finrank F (X.1 ⊓ a.ker : Space E)
    by_cases p : hit a X.1
    · obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero (show Module.finrank F X.1 ≠ 0 from by omega)
      rw [rank_cut p (show Module.finrank F X.1 = d+1 from e)]
      omega
    rw [inf_eq_left.mpr (miss p)]
    omega

end Shannon.Layer.Active.Chain.Cross
