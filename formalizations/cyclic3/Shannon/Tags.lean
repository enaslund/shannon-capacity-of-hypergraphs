module

public import Shannon.Family
public import Shannon.Separation

/-!
# Local checks for the parity recursion

A site consists of a cell of the fifteen-word family and a single P tag.
Even and odd prefixes have different base trees. Only an odd mask can
carry the extra marker group.
-/

@[expose] public section
namespace Shannon.Parity
open Family Shannon.Tree

abbrev Site := Cell × Digit
def site := model.prod repeatModel
def host : Host Site := ⟨site, fun _ => 1⟩
def test := both weak tagTest

lemma test_of_read {x y z : Site} (h : site.H x y z) : test x y z :=
  Bool.and_eq_true_iff.mpr ⟨(internal _ _ _).mp h.1, tag_true h.2⟩

lemma symmetric : Symmetric3 site.H := by
  have hc : Symmetric3 Cyclic3 := by
    constructor <;> decide
  have hd : Symmetric3 model.H := ⟨fun h _ => hc.left (h _), fun h _ => hc.right (h _)⟩
  have hr : Symmetric3 repeatModel.H := by
    constructor <;> simp only [repeatModel] <;> grind
  exact hd.prod hr

def bit (b : Bool) : Digit := if b then 1 else 0

def centers := group 3 fun i => (Cell.o i, i+2)
def marks (b : Bool) := group 3 fun i => (Cell.o i, i+1-bit b)

def even (b : Bool) :=
  binary (pair (group 3 fun i => (Cell.x i, i+bit b)) (group 3 fun i => (Cell.y i, i+bit b)))
    (group 6 fun e => (Cell.z e, bit b - (edge e).1 - (edge e).2))

def arm (b : Bool) (h : Digit) :=
  group 6 fun e => (Cell.z e, (if b then (edge e).2 else (edge e).1) + h)

def odd (b : Bool) :=
  signed (group 3 fun i => (if b then Cell.y i else Cell.x i, i+2)) (arm b 0) (arm b 1)

def base (b p : Bool) : Tree Site := if p then odd b else even b

/-- All possible entries at this parity, including any attached marker. -/
def layer (b p : Bool) := (base b p).words ++ (if p then (marks b).words else [])

lemma centers_ok : centers.check test := by decide +kernel
lemma marks_ok : ∀ b, (marks b).check test := by decide +kernel
lemma even_ok : ∀ b, (even b).check test := by decide +kernel
lemma odd_ok : ∀ b, (odd b).check test := by decide +kernel

set_option maxHeartbeats 3000000 in
private lemma twice : ∀ b p, apart test (marks b).words (marks b).words (base b p).words := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma once : ∀ b, apart test (marks b).words (layer b false) (layer b true) := by
  decide +kernel

private lemma root_two : ∀ b, apart test centers.words centers.words (even b).words := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private lemma root_one : ∀ p, apart test centers.words (layer false p) (layer true p) := by
  decide +kernel

private lemma excludes {a b c : List Site} (h : apart test a b c)
    {x y z} (hx : x ∈ a) (hy : y ∈ b) (hz : z ∈ c) (hw : site.H x y z) : False := by
  simp only [apart, List.all_eq_true, Bool.not_eq_true'] at h
  exact Bool.noConfusion ((h x hx y hy z hz).symm.trans (test_of_read hw))

lemma two_marks {b p : Bool} {x y z} (hx : x ∈ (marks b).words) (hy : y ∈ (marks b).words)
    (hz : z ∈ (base b p).words) (h : site.H x y z) : False :=
  excludes (twice b p) hx hy hz h

lemma one_mark {b p : Bool} {x y z} (hx : x ∈ (marks b).words) (hy : y ∈ layer b p)
    (hz : z ∈ layer b (!p)) (h : site.H x y z) : False := by
  cases p
  · exact excludes (once b) hx hy hz h
  · exact excludes (once b) hx hz hy (symmetric.right h)

lemma two_centers {b : Bool} {x y z} (hx : x ∈ centers.words) (hy : y ∈ centers.words)
    (hz : z ∈ (even b).words) (h : site.H x y z) : False :=
  excludes (root_two b) hx hy hz h

lemma one_center {p : Bool} {x y z} (hx : x ∈ centers.words) (hy : y ∈ layer false p)
    (hz : z ∈ layer true p) (h : site.H x y z) : False :=
  excludes (root_one p) hx hy hz h

variable (V : Valuation)

private lemma offers (t : Tree Site) (ht : t.check test) :
    Has V host (fun x => x ∈ t.words) (t.value V (fun _ => 1)) :=
  t.checked ht (fun _ _ _ => test_of_read) fun _ => zero_le_one

lemma center_value : Has V host (fun x => x ∈ centers.words) 3 := by
  simpa [centers, value_group] using offers V _ centers_ok

lemma mark_value (b) : Has V host (fun x => x ∈ (marks b).words) 3 := by
  simpa [marks, value_group] using offers V _ (marks_ok b)

lemma even_value (b) : Has V host (fun x => x ∈ (even b).words) (3 * (2 * V.B 1 1)) := by
  have h := offers V _ (even_ok b)
  norm_num [even, value_group, value_pair, value_binary] at h
  have e : V.B 6 6 = 3 * (2 * V.B 1 1) := by
    rw [← mul_assoc, show (3:ℝ)*2 = 6 by norm_num]
    simpa using V.B_gauge.scale (by norm_num : (0:ℝ) ≤ 6) 1 1
  rwa [e] at h

lemma odd_value (b) : Has V host (fun x => x ∈ (odd b).words) (3 * V.F 1 2) := by
  have h := offers V _ (odd_ok b)
  norm_num [odd, arm, value_group, value_signed] at h
  simp [odd, arm]
  have e : V.A 3 6 6 = 3 * V.F 1 2 := by
    convert V.F_gauge.scale (by norm_num : (0:ℝ) ≤ 3) 1 2 using 1; norm_num [Valuation.F]
  rwa [e] at h

end Shannon.Parity
