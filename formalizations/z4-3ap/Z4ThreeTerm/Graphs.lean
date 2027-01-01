module

public import Z4ThreeTerm.Arithmetic

/-!
# Two copies of an affine basis

The parity pairs are edges in a complete bipartite graph. The first
class is an affine basis, followed by individual edges and a last class
of omitted edges. Vertex labels specify the linear projection for each
individual edge.
-/

@[expose] public section

namespace Z4ThreeTerm.Rec
open Finset

/-! ## An ordered bipartite graph with a spanning tree -/

theorem pull {A B : Board} {tag : ℕ → ℕ} {u : ℝ} (pay : Pays B u)
    (f : Letter → Letter) (ok : ∀ x, B.valid x → A.valid (f x) ∧ tag (f x).1 = 0)
    (lift : ∀ x y z, B.valid x → B.valid y → B.valid z →
      Hits (f x) (f y) (f z) → Hits x y z) :
    Offers A tag .off 0 u := by
  obtain ⟨c, hc, p⟩ := pay
  refine ⟨c, hc, fun n => ?_⟩
  obtain ⟨C, hC⟩ := p n
  let T : Tile A tag .off 0 n :=
    { Key := C.Key
      sym x j _ := f (C.word x j)
      inside x j _ _ := ok _ (C.inside _ _)
      move := by simp [good, marked, Kind.mask]
      free := fun x y z _ _ _ _ h =>
        C.sep x y z (fun j => lift _ _ _ (C.inside _ _) (C.inside _ _) (C.inside _ _) (h j)) }
  exact ⟨T, hC⟩

/-- If the initial class contains an affine copy of the standard basis
(including zero), it inherits every rate for that basis. A left inverse
on the columns suffices to reflect midpoint equations. -/
theorem affineBasis {A : Board} {tag : ℕ → ℕ} {d : ℕ} {u : ℝ}
    (point : ℕ → ℕ) (R : List ℕ)
    (inv : ∀ i < d, linear R (point 0 ^^^ point (i + 1)) = 2 ^ i)
    (ok : ∀ i ≤ d, A.valid (point i, 0) ∧ tag (point i) = 0)
    (hu : Pays (Basis d) u) : Offers A tag .off 0 u := by
  let C := List.ofFn fun i : Fin d => point 0 ^^^ point (i.val + 1)
  have left : ∀ i < d, linear R (linear C (2 ^ i)) = 2 ^ i := by
    intro i hi
    unfold C
    rw [linear_ofFn _ hi]
    exact inv _ hi
  have axis_image (a : ℕ) (ha : a ≤ d) :
      point 0 ^^^ linear C (axis a) = point a := by
    cases a with
    | zero => simp [axis]
    | succ j =>
      unfold C
      rw [axis, linear_ofFn _ (show j < d from ha), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  apply pull hu (fun x => (point 0 ^^^ linear C x.1, linear C x.2))
  · intro x hx
    obtain ⟨i, hi, e⟩ := hx.2.2
    simp only [e, axis_image i hi]
    obtain ⟨valid, tag_eq⟩ := ok i hi
    refine ⟨⟨valid.1, linear_lt ?_ _, valid.2.2⟩, tag_eq⟩
    intro c hc
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    exact Nat.xor_lt_two_pow (ok 0 (Nat.zero_le _)).1.1 (ok _ j.isLt).1.1
  · intro x y z hx hy hz e
    have inj {a b : ℕ} (ha : a < 2 ^ d) (hb : b < 2 ^ d)
        (eq : linear C a = linear C b) : a = b :=
      (inv_linear _ _ left ha).symm.trans ((congrArg (linear R) eq).trans (inv_linear _ _ left hb))
    refine ⟨inj hx.1 hz.1 (cancel e.1), inj hy.1
      (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx.1 hx.2.1) hz.2.1) ?_⟩
    rw [linear_xor, linear_xor]
    apply cancel (a := point 0)
    rw [← Nat.xor_assoc, ← Nat.xor_assoc]
    exact e.2

structure Walk where
  b : ℕ
  r : ℕ
  atE : ℕ → ℕ

namespace Walk

def N (G : Walk) := 2 * G.b + 1 + G.r
def point (G : Walk) (j : ℕ) := edge G.b (G.atE j)

structure Sound (G : Walk) : Prop where
  pos : 0 < G.b
  short : G.N < (G.b + 1) ^ 2
  bound : ∀ j < G.N, G.atE j < (G.b + 1) ^ 2
  inj : ∀ j < G.N, ∀ l < G.N, G.atE j = G.atE l → j = l

noncomputable def pos (G : Walk) (p : ℕ) :=
  open Classical in
  if h : ∃ j < G.N, G.point j = p then h.choose else G.N

noncomputable def tag (G : Walk) (p : ℕ) := G.pos p - 2 * G.b
variable {G : Walk}

theorem Sound.point_ok (h : G.Sound) {j : ℕ} (hj : j < G.N) :
    (Cross G.b).valid (G.point j, 0) := edge_ok (h.bound _ hj)

theorem Sound.here (h : G.Sound) {j : ℕ} (hj : j < G.N) :
    G.tag (G.point j) = j - 2 * G.b := by
  unfold tag Walk.pos
  have e : ∃ k < G.N, G.point k = G.point j := ⟨j, hj, rfl⟩
  rw [dite_eq_left e, h.inj _ e.choose_spec.1 j hj (edge_inj (h.bound _ e.choose_spec.1)
    (h.bound _ hj) e.choose_spec.2)]

theorem early {p j : ℕ} (hj : j ≤ G.N) (h : G.tag p < j - 2 * G.b) :
    ∃ k < j, G.point k = p := by
  unfold tag Walk.pos at h
  split at h
  · rename_i e
    exact ⟨e.choose, by omega, e.choose_spec.2⟩
  · omega

theorem unique {p j : ℕ} (hj : j < G.N) (hp : 2 * G.b < j)
    (h : G.tag p = j - 2 * G.b) : G.point j = p := by
  unfold tag Walk.pos at h
  split at h
  · rename_i e
    rw [← show e.choose = j by omega]
    exact e.choose_spec.2
  · omega

theorem Sound.omitted (h : G.Sound) :
    Offers (Cross G.b) G.tag .off (1 + G.r)
      (↑((G.b + 1) ^ 2 - G.N : ℕ) * 2 ^ (2 * G.b - 2)) := by
  let all := range ((G.b + 1) ^ 2)
  let used := (range G.N).image G.atE
  let rest := all \ used
  have small (x : ↥rest) : x.val < (G.b + 1) ^ 2 :=
    mem_range.mp (mem_sdiff.mp x.property).1
  have size : rest.card = (G.b + 1) ^ 2 - G.N := by
    have hs : used ⊆ all := by
      intro e he
      obtain ⟨j, hj, rfl⟩ := mem_image.mp he
      exact mem_range.mpr (h.bound _ (mem_range.mp hj))
    rw [show rest = all \ used by rfl, card_sdiff_of_subset hs, card_range,
      show used.card = G.N from (card_image_of_injOn (fun j hj k hk => h.inj _ (mem_range.mp hj)
        _ (mem_range.mp hk))).trans (card_range _)]
  have ht (x : ↥rest) : G.tag (edge G.b x.val) = 1 + G.r := by
    unfold tag Walk.pos
    split
    · rename_i ex
      obtain ⟨j, hj, he⟩ := ex
      have hh : x.val ∈ used := mem_image.mpr
        ⟨j, mem_range.mpr hj, edge_inj (h.bound _ hj) (small x) he⟩
      exact ((mem_sdiff.mp x.property).2 hh).elim
    · unfold N; omega
  have hd : 4 * 2 ^ (2 * G.b - 2) ≤ 2 ^ (Cross G.b).dim := by
    rw [show 4 = 2 ^ 2 by rfl, ← pow_add]
    have := h.pos
    apply Nat.pow_le_pow_right (by decide)
    simp [Cross, Grid, Basis]
    omega
  have eq := flagOffer (A := Cross G.b) (tag := G.tag) (i := 1 + G.r)
    (fun x : ↥rest => edge G.b x.val) (fun x => pairFlag G.b x.val)
    4 (2 ^ (2 * G.b - 2)) (by decide) hd (fun _ _ => pairFlag_bound _ _ _)
    (fun _ => pairFlag_linear _ _) (fun x y e => Subtype.ext (edge_inj (small x) (small y) e))
    (fun x => ⟨edge_ok (small x), ht x⟩)
    (fun x _ hp _ => flag_separates (small x) hp)
  simpa [size] using eq

def leftTest (G : Walk) (R : List ℕ) : Bool :=
  every (fun i => linear R (G.point 0 ^^^ G.point (i + 1)) == 2 ^ i) (2 * G.b)

theorem Sound.tree (h : G.Sound) {R : List ℕ} (left : G.leftTest R)
    {u : ℝ} (hu : Pays (Basis (2 * G.b)) u) :
    Offers (Cross G.b) G.tag .off 0 u := by
  refine affineBasis G.point R (fun i hi => eq_of_beq (every_iff.mp left i hi)) ?_ hu
  intro i hi
  have hin : i < G.N := by unfold N; omega
  exact ⟨h.point_ok hin, (h.here hin).trans (Nat.sub_eq_zero_of_le hi)⟩

end Walk

/-! ## Projection certificates using labels on vertices -/

def uniqueBelow (f : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, seen => !seen.testBit (f n) && uniqueBelow f n (seen ||| 2 ^ (f n))

theorem uniqueBelow_ok {f : ℕ → ℕ} {n seen : ℕ} (h : uniqueBelow f n seen) :
    (∀ j < n, seen.testBit (f j) = false) ∧
      (∀ j < n, ∀ i < n, f j = f i → j = i) := by
  induction n generalizing seen with
  | zero => simp
  | succ n ih =>
    simp only [uniqueBelow, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨r, s⟩ := ih h.2
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_false_iff,
      decide_eq_false_iff_not] at r
    constructor
    · intro j hj
      by_cases e : j = n
      · exact e.symm ▸ h.1
      exact (r _ (by omega)).1
    · intro j hj i hi e
      by_cases a : j = n
      · subst j
        by_contra ne
        exact (r i (by omega)).2 e
      by_cases c : i = n
      · subst i
        exact ((r j (by omega)).2 e.symm).elim
      exact s _ (by omega) _ (by omega) e

namespace Walk

def valid (G : Walk) : Bool :=
  decide (0 < G.b) && decide (G.N < (G.b + 1) ^ 2) &&
    every (fun j => decide (G.atE j < (G.b + 1) ^ 2)) G.N && uniqueBelow G.atE G.N 0

theorem sound {G : Walk} (h : G.valid) : G.Sound := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, every_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, (uniqueBelow_ok h.2).2⟩

end Walk

/-- A projection specified by one binary label at each vertex, and
optional preimages of the coordinate vectors via pairs of edges. -/
structure Levels where
  k : ℕ
  left : ℕ
  right : ℕ
  undo : ℕ

namespace Levels
variable {G : Walk} {b i : ℕ} {L : Levels}

def column (k tape j : ℕ) := if j = 0 then 0 else get k tape (j - 1)
def cols (b k tape : ℕ) := List.ofFn (fun i : Fin b => column k tape (i.val + 1))
def val (L : Levels) (b e : ℕ) :=
  column L.k L.left (e / (b + 1)) ^^^ column L.k L.right (e % (b + 1))

def π (L : Levels) (b p : ℕ) :=
  linear (cols b L.k L.left) (p % 2 ^ b) ^^^ linear (cols b L.k L.right) (p / 2 ^ b)

theorem col_axis {i : ℕ} (hi : i ≤ b) (k tape : ℕ) :
    linear (cols b k tape) (axis i) = column k tape i := by
  cases i with
  | zero => simp [column, axis]
  | succ i =>
    rw [axis, cols, linear_ofFn _ (show i < b from hi)]

theorem project {e : ℕ} (he : e < (b + 1) ^ 2) :
    L.π b (edge b e) = L.val b e := by
  rw [π, edge_low he, edge_high he, col_axis (parts he).1, col_axis (parts he).2]
  rfl

theorem lin (L : Levels) (b a c : ℕ) : L.π b (a ^^^ c) = L.π b a ^^^ L.π b c := by
  unfold π
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, linear_xor, linear_xor, exchange]

theorem bound (L : Levels) (b x : ℕ) : L.π b x < 2 ^ L.k := by
  have h (t : ℕ) : ∀ c ∈ cols b L.k t, c < 2 ^ L.k := by
    intro c hc
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
    simp [column, get, Nat.mod_lt _ (show 0 < 2 ^ L.k by positivity)]
  exact Nat.xor_lt_two_pow (linear_lt (h _) _) (linear_lt (h _) _)

def before (G : Walk) (j : ℕ) (L : Levels) :=
  let v := L.val G.b (G.atE j)
  every (fun m => far L.k (v ^^^ L.val G.b (G.atE m))) j

theorem past (h : G.Sound) (hj : i < G.N) (hv : before G i L)
    (y : ℕ) (hy : G.tag y < i - 2 * G.b) :
    far L.k (L.π G.b (G.point i ^^^ y)) := by
  obtain ⟨m, hm, rfl⟩ := Walk.early hj.le hy
  rw [lin, Walk.point, Walk.point, project (h.bound _ hj), project (h.bound _ (hm.trans hj))]
  exact every_iff.mp hv _ hm

def invTest (b : ℕ) (L : Levels) :=
  every (fun j =>
    let a := get 16 L.undo (2 * j)
    let c := get 16 L.undo (2 * j + 1)
    decide (a < (b + 1) ^ 2) && decide (c < (b + 1) ^ 2) &&
      ((L.val b a ^^^ L.val b c) == 2 ^ j)) L.k

theorem onto (h : invTest b L) (x : ℕ) (hx : x < 2 ^ L.k) :
    ∃ z : Fin (2 ^ (Cross b).dim), L.π b z = x := by
  let c (j : ℕ) := edge b (get 16 L.undo (2 * j)) ^^^ edge b (get 16 L.undo (2 * j + 1))
  let C := List.ofFn fun j : Fin L.k => c j
  have unit (j : ℕ) (hj : j < L.k) :
      L.π b (c j) = 2 ^ j ∧ c j < 2 ^ (Cross b).dim := by
    have t := every_iff.mp h _ hj
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at t
    refine ⟨?_, Nat.xor_lt_two_pow (edge_ok t.1.1).1 (edge_ok t.1.2).1⟩
    unfold c
    rw [lin, project t.1.1, project t.1.2, t.2]
  have hc : ∀ u ∈ C, u < 2 ^ (Cross b).dim := by
    intro u hu
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
    exact (unit _ j.isLt).2
  refine ⟨⟨linear C x, linear_lt hc _⟩, ?_⟩
  apply by_axes (f := fun a => L.π b (linear C a)) (g := id)
    (by intros; rw [linear_xor, lin]) (by intros; rfl) _ x hx
  intro j hj
  unfold C
  rw [linear_ofFn _ hj]
  exact (unit j hj).1

def test (G : Walk) (i : ℕ) (L : Levels) :=
  before G (2 * G.b + 1 + i) L && (kind L.k == .off || invTest G.b L)

def weight (b : ℕ) (L : Levels) :=
  if kind L.k = .off then 2 ^ (2 * b) * vol L.k (L.k / 2) / 2 ^ L.k
  else 2 ^ (2 * b) / 2 ^ L.k

theorem offer (h : G.Sound) (hi : i < G.r) (hv : test G i L) :
    Offers (Cross G.b) G.tag (kind L.k) (i + 1) (L.weight G.b : ℝ) := by
  let j := 2 * G.b + 1 + i
  have hj : j < G.N := by unfold Walk.N j; omega
  have he : j - 2 * G.b = i + 1 := by unfold j; omega
  have hp : 2 * G.b < j := by unfold j; omega
  have ed : 2 * G.b = (Cross G.b).dim := by simp [two_mul, Cross, Grid, Basis]
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
  rw [weight, ed, ← he]
  by_cases e : kind L.k = .off
  · rw [ite_eq_left e, e]
    exact ballOffer (h.point_ok hj) (h.here hj) (fun _ => Walk.unique hj hp) (lin L G.b)
      (past h hj hv.1) (bound L G.b)
  · rw [ite_eq_right e]
    exact digitOffer (h.point_ok hj) (h.here hj) (fun _ => Walk.unique hj hp) (lin L G.b)
      (past h hj hv.1) (bound L G.b) e (onto (hv.2.resolve_left e))

end Levels

/-! ## The graph recursion -/

theorem start (a : Aux coins) {b x : ℕ}
    (hb : 0 < b) (lo : Q ≤ x) (hi : x < (2 ^ b + b * 2 ^ (b - 1)) * Q) :
    Pays (Basis b) (x / (Q : ℝ)) := by
  apply basis_basic coins a hb
  · rw [one_le_div qp]
    exact_mod_cast lo
  · rw [div_lt_iff₀ qp]
    exact_mod_cast hi

namespace Walk

def menu (G : Walk) (L : ℕ → Levels) (child : ℕ) : ℕ → Cost
  | 0 => ⟨.off, child⟩
  | i + 1 => if i < G.r then ⟨kind (L i).k, (L i).weight G.b * Q⟩
    else ⟨.off, ((G.b + 1) ^ 2 - G.N) * 2 ^ (2 * G.b - 2) * Q⟩

def check (G : Walk) (L : ℕ → Levels) (child x : ℕ) :=
  let f := menu G L child
  rich f (G.r + 2) && decide (Q ≤ x) &&
    decide (x ^ 2 < total (fun i => (f i).price) (G.r + 2))

def inspect (G : Walk) (L : ℕ → Levels) (i : ℕ) := Levels.test G i (L i)

theorem recurse (a : Aux coins) (G : Walk) (R : List ℕ) (L : ℕ → Levels)
    (child x : ℕ) (h : G.valid) (hR : G.leftTest R)
    (hL : segment (G.inspect L) 0 G.r)
    (hc : G.check L child x)
    (input : Pays (Basis (2 * G.b)) (child / (Q : ℝ))) :
    Pays (Basis G.b) (x / (Q : ℝ)) := by
  have hs := sound h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hu : 1 ≤ x / (Q : ℝ) := (one_le_div qp).mpr (by exact_mod_cast hc.1.2)
  apply Pays.sqrt (basis_zero _) hu
  change Pays (Cross G.b) _
  apply payCost (tag := G.tag) a (cross_zero _) (by omega : 0 < G.r + 2)
    (menu G L child) hc.1.1 (S := 1) one_pos qp _ (one_le_pow₀ hu)
  · rw [one_mul, div_pow, sq (Q : ℝ), div_lt_div_iff_of_pos_right (mul_pos qp qp)]
    exact_mod_cast hc.2
  · intro j hj
    cases j with
    | zero =>
      rw [one_mul]
      exact hs.tree hR input
    | succ j =>
      rw [one_mul, menu]
      by_cases e : j < G.r
      · rw [ite_eq_left e]
        simp only [Nat.cast_mul, mul_div_cancel_right₀ _ qp.ne']
        exact Levels.offer hs e (cover hL _ e)
      · rw [ite_eq_right e, show j + 1 = 1 + G.r by omega]
        simp only [Nat.cast_mul, mul_div_cancel_right₀ _ qp.ne', Nat.cast_pow, Nat.cast_ofNat]
        exact hs.omitted

end Walk

end Z4ThreeTerm.Rec
