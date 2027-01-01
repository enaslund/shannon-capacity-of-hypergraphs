module

public import Shannon.Input

@[expose] public section

/-!
# From a table to a price for three positions

A packet supplies either the joint program or one of three individual
programs. A quartic w allows a fraction w² of a position to run its
individual program. Taking t = 5/6 in the matching lemma gives the
polynomial expression in `blend`.
-/

namespace Shannon.TernaryCorner
open Finset Quad Tiles Profile CRT
noncomputable section

structure Packet where
  tab : Table
  coeff : ℕ → ℕ

namespace Packet
variable {b : ℕ} (a : Packet) (I : Fin b → Patch)

def U (i : ℕ) := Amp.poly (a.coeff i)
def income (p : Point) := a.tab.value (laws I p) (fun i => a.U i p)

def batch : Batch where
  B := initial I
  C s i := Amp.approx 4 (a.coeff i) s
  A s i := Amp.approx 6 (a.coeff i) s

def raw (x y : Node) := CRT.raw a.tab (a.batch I) x y
def price (p : Pair) : ℝ := a.raw I p.1 p.2 / (Factors.den : ℝ)

structure Valid : Prop where
  tab : a.tab.Valid b
  size : Fold.normTest a.tab ((a.batch I).values a.tab none)

theorem good : Factors.Good (Factors.real a.tab (laws I) a.U) ((a.batch I).values a.tab) := by
  apply Factors.make_good
  · exact sample_initial I
  · exact fun _ => Amp.sample _ (by decide)
  · exact fun _ => Amp.sample _ (by decide)

theorem Valid.approx {a : Packet} {I : Fin b → Patch} (h : a.Valid I) :
    Approx (a.income I) (a.price I) 300 13 := by
  have m := Fold.small_of_test _ _ h.size
  have k := a.good I
  have eq : a.price I = fun p => Factors.eval
      (((a.batch I).values a.tab (some p)).first a.tab)
      (((a.batch I).values a.tab (some p)).second a.tab) :=
    funext fun p => CRT.raw_eq k m p.1 p.2
  rw [eq]
  exact k.approx _ m

end Packet

def blend (w s : J → ℝ) (z : ℝ) :=
  let q := z * ∏ j, (6/5)*(1 - w j^2)
  (∑ j, w j^2 * s j) + (5/6)*q*(5-2*q)

private theorem blend_approx {w s : J → FieldFn} {v : J → Pair → ℝ} {z : FieldFn}
    {q : Pair → ℝ} (a : ∀ j, Major (w j) (1/2)) (b : ∀ j, Approx (s j) (v j) 300 13)
    (c : Approx z q 300 13) :
    Approx (fun p => blend (fun j => w j p) (fun j => s j p) (z p))
      (fun p => blend (fun j => w j (loc p)) (fun j => v j p) (q p)) 2000000 26 := by
  have e (j) := Approx.of_major ((a j).pow 2)
  have u := Approx.sum fun j => (e j).mul (b j)
  have t := Approx.prod fun j => (Approx.const (6/5) (by norm_num)).mul
    ((Approx.const 1 zero_le_one).sub (e j))
  simp only [prod_const,card_univ,Fintype.card_fin] at t
  have g := c.mul t
  have k := ((Approx.const (5/6) (by norm_num)).mul g).mul
    (((Approx.const 5 (by norm_num)).mono le_rfl (show 0 ≤ 0+(13+0) by decide)).sub
      ((Approx.const 2 (by norm_num)).mul g))
  have h := (u.mono le_rfl (show 0+13 ≤ 26 by decide)).add k
  refine h.mono ?_ le_rfl
  norm_num

structure Scheme where
  joint : Packet
  solo : J → Packet
  w : J → ℕ

namespace Scheme

def whole (i : J) (j : J) : Patch := (i,j)
def alone (i j : J) (_ : Fin 1) : Patch := (i,j)

variable (a : Scheme) (i : J)

def W (j) := Amp.poly (a.w j)
def value (p : Point) := blend (fun j => a.W j p)
  (fun j => (a.solo j).income (alone i j) p) (a.joint.income (whole i) p)
def price (p : Pair) := blend (fun j => a.W j (loc p))
  (fun j => (a.solo j).price (alone i j) p) (a.joint.price (whole i) p)

structure Valid : Prop where
  joint : a.joint.Valid (whole i)
  solo : ∀ j, (a.solo j).Valid (alone i j)
  bounded : ∀ j, 2*Amp.norm (a.w j) ≤ Amp.unit

variable {a i}

theorem Valid.major (h : a.Valid i) (j : J) : Major (a.W j) (1/2) := by
  apply (Amp.major _).mono
  have u : (0:ℝ) < Amp.unit := by norm_num [Amp.unit,scale]
  have v : 2*(Amp.norm (a.w j) : ℝ) ≤ Amp.unit := by exact_mod_cast h.bounded j
  rw [div_le_iff₀ u]
  linarith

theorem Valid.approx (h : a.Valid i) : Approx (a.value i) (a.price i) 2000000 26 :=
  blend_approx h.major (fun j => (h.solo j).approx) h.joint.approx

theorem Valid.priced (h : a.Valid i) (p : Point) (hp : Square p) :
    Priced 3 (group f i p) (a.value i p) := by
  have u (j) : Earns 3 (group f i p j) ((a.solo j).income (alone i j) p) :=
    (h.solo j).tab.solo (law f (i,j) p) (fun k => (a.solo j).U k p)
  have v : Earns 3 (together (group f i p)) (a.joint.income (whole i) p) :=
    h.joint.tab.earns (laws (whole i) p) (fun k => a.joint.U k p)
  let t (j) := (6/5)*(1-a.W j p ^ 2)
  have l (j) : 0 ≤ t j := by
    have r := (h.major j).point p hp.1 hp.2
    unfold t
    nlinarith [sq_abs (a.W j p),abs_nonneg (a.W j p)]
  have r (j) : 5/6*t j ≤ 1 := by unfold t; nlinarith [sq_nonneg (a.W j p)]
  have e (j) : 1-5/6*t j = a.W j p ^ 2 := by unfold t; ring
  simpa only [value,blend,combined,e,t] using Priced.combine u v (by norm_num) l r

end Scheme

end
end Shannon.TernaryCorner
