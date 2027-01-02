module

public import F5Four.Interval

/-! # Enclosures for the one- and two-site averages -/

@[expose] public section
noncomputable section
namespace Shannon.Four.Cert
open Finset

def mean (g : Plane → Box) : Box := divide (accum planeList g) 25

private lemma nd : planeList.Nodup := by decide +kernel

private lemma enclose_mean {f : Plane → ℝ} {g : Plane → Box}
    (h : ∀ z, Encl 1 (f z) (g z)) : Encl 1 (avg f) (mean g) := by
  have e := Encl.sum _ nd f g (fun z _ => h z)
  rw [show planeList.toFinset = univ by ext; simp [mem_plane]] at e
  rw [avg, show size Plane = ((25 : ℕ) : ℝ) by norm_num [size, Plane, F, ZMod.card]]
  exact e.div (by decide)

def num (j : F) (u : Bool) (m : Mode) (v : Plane) := rhoN j * hits j u m v

private lemma eta_num (j : F) (u : Bool) (m : Mode) (v : Plane) :
    eta j u m v = (num j u m v : ℝ) / ((denom^2 : ℕ) : ℝ) := by
  rw [eta, rho, num, Nat.cast_mul]
  push_cast
  ring

def byBool (b : Bool) (f : Bool → Box) := if b then f true else f false

@[simp] lemma byBool_apply (b : Bool) (f : Bool → Box) : byBool b f = f b := by
  cases b <;> rfl

-- Reduce the family indices and multiplicities before enumerating points.
def single (q : Node) (j : F) :=
  byValue j fun i => mean fun v => power q (num i false 0 v) (denom^2)

def joint (q : Node) (j k : F) :=
  byValue j fun a => byValue k fun b =>
    mean fun v => mean fun w => power q (num a false 0 v + num b false 0 w) (denom^2)

def mixed (q : Node) (j : F) (u : Bool) (r s : ℕ) :=
  byValue j fun k => byBool u fun t => byNat r fun a => byNat s fun b =>
    mean fun v => power q
      (a * num (-k) t 1 v + b * num (2*k) t 2 v) (100*denom^2)

def posTerm (q : Node) (j : F) :=
  byValue j fun k => mean fun v => power q (num k false 3 v + num (3*k) false 4 v) (denom^2)

def negTerm (q : Node) (j : F) :=
  byValue j fun k => mean fun v => power q (num (3*k) false 5 v) (denom^2)

lemma single_spec (q : Node) (j : F) : Encl 1 (moment q.p j) (single q j) := by
  simp only [single, byValue_apply]
  apply enclose_mean
  intro v
  rw [eta_num]
  exact power_encl _ _ _ (by decide)

lemma joint_spec (q : Node) (j k : F) : Encl 1 (pairMoment q.p j k) (joint q j k) := by
  simp only [joint, byValue_apply]
  apply enclose_mean
  intro v
  apply enclose_mean
  intro w
  rw [eta_num, eta_num, ← add_div, ← Nat.cast_add]
  exact power_encl _ _ _ (by decide)

lemma mixed_spec (q : Node) (j : F) (n r s : ℕ) :
    Encl 1 (mix q.p j n (r/100) (s/100)) (mixed q j (many (n+1)) r s) := by
  simp only [mixed, byValue_apply, byBool_apply, byNat_apply]
  apply enclose_mean
  intro v
  convert power_encl q
    (r * num (-j) (many (n+1)) 1 v + s * num (2*j) (many (n+1)) 2 v)
    (100*denom^2) (by decide) using 2
  rw [blend, eta_num, eta_num]
  push_cast
  ring

lemma pos_spec (q : Node) (j : F) : Encl 1 (plus q.p j) (posTerm q j) := by
  simp only [posTerm, byValue_apply]
  apply enclose_mean
  intro v
  rw [eta_num, eta_num, ← add_div, ← Nat.cast_add]
  exact power_encl _ _ _ (by decide)

lemma neg_spec (q : Node) (j : F) : Encl 1 (minus q.p j) (negTerm q j) := by
  simp only [negTerm, byValue_apply]
  apply enclose_mean
  intro v
  rw [eta_num]
  exact power_encl _ _ _ (by decide)

end Shannon.Four.Cert
