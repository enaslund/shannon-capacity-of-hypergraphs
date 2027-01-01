module

public import F5AP.Period
public import Mathlib.Algebra.Field.ZMod
public import Shannon.RateLimit
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-!
# Checking lists in 𝔽₅³

The integer 25a + 5b + c denotes (a,b,c). To exclude a progression with
midpoint y and endpoint x, test the bit for y+y-x in the third list.
The same mask checks equality or inclusion of supports independently
of the order of the lists.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five
open Tensor

abbrev F := ZMod 5
abbrev Tri := F × F × F

def pt (i : ℕ) : Tri := (↑(i/25), ↑(i/5), ↑i)

def pts (l : List ℕ) : Set Tri := {x | ∃ i ∈ l, pt i = x}

@[simp] lemma pts_nil : pts [] = ∅ := by ext; simp [pts]

lemma pts_cons (i : ℕ) (l) : pts (i::l) = {pt i} ∪ pts l := by
  ext; simp [pts, eq_comm]

lemma pts_append (l r) : pts (l ++ r) = pts l ∪ pts r := by
  ext; simp [pts, or_and_right, exists_or]

def num (x : Tri) : ℕ := 25*x.1.val + 5*x.2.1.val + x.2.2.val

def mask : List ℕ → ℕ
  | [] => 0
  | i :: t => (1 <<< num (pt i)) ||| mask t

lemma num_lt (x : Tri) : num x < 125 := by
  have := ZMod.val_lt x.1
  have := ZMod.val_lt x.2.1
  have := ZMod.val_lt x.2.2
  unfold num
  omega

lemma num_inj : Function.Injective num := by
  intro x y e
  have := ZMod.val_lt x.2.1
  have := ZMod.val_lt x.2.2
  have := ZMod.val_lt y.2.1
  have := ZMod.val_lt y.2.2
  unfold num at e
  exact Prod.ext (ZMod.val_injective 5 (by omega))
    (Prod.ext (ZMod.val_injective 5 (by omega)) (ZMod.val_injective 5 (by omega)))

lemma mask_mem (l : List ℕ) (n : ℕ) :
    (mask l).testBit n = true ↔ ∃ x ∈ pts l, num x = n := by
  induction l with
  | nil => simp [mask]
  | cons i l ih =>
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, ih, pts_cons,Set.mem_union,
      or_and_right, exists_or, Set.mem_singleton_iff, exists_eq_left]
    simp [Nat.testBit_shiftLeft,Nat.testBit_one_eq_true_iff_self_eq_zero]
    exact or_congr (by omega) Iff.rfl

lemma test_mask (l : List ℕ) (x : Tri) : (mask l).testBit (num x) = true ↔ x ∈ pts l := by
  simp [mask_mem,num_inj.eq_iff]

/-- Two lists with the same support may be substituted in any check. -/
lemma pts_eq {l r} (h : mask l = mask r) : pts l = pts r := by
  ext; rw [← test_mask,h,test_mask]

lemma pts_sub {l r} (h : mask l ||| mask r = mask r) : pts l ⊆ pts r := by
  intro x hx
  rw [← test_mask,← h,Nat.testBit_or,(test_mask l _).mpr hx]; rfl

def check (ys xs zs : List ℕ) : Bool :=
  let s := mask zs
  ys.all fun i => xs.all fun j => !s.testBit (num (pt i + pt i - pt j))

lemma checked {ys xs zs} (h : check ys xs zs = true) : Apart (pts ys) (pts xs) (pts zs) := by
  simp only [check, List.all_eq_true, Bool.not_eq_true'] at h
  rintro _ _ z ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ hz he
  have e := h i hi j hj
  rw [← he, add_sub_cancel_left, (test_mask zs _).mpr hz] at e
  contradiction

/-- Retain a final block t. The extra set u is only used for markers,
where it suffices to check against one ordinary endpoint. -/
def peel (t u : List ℕ) : List ℕ → Bool
  | [] => true
  | i::l => check [i] (i::l ++ t) (l ++ t ++ u) && peel t u l

def digits (s : F → Bool) := {x | s x = true}

def fits (s : F → Bool) (l : List ℕ) : Bool :=
  l.all fun i => s (pt i).1 && s (pt i).2.1 && s (pt i).2.2

variable {T : Graph} {V : Global T} {s : F → Bool} {d k : ℕ}

/-- k units may be charged for one point. d units suffice for the room. -/
structure Scale (V : Global T) (s : F → Bool) (d k : ℕ) where
  unit : ℝ
  pos : 0 < unit
  one : k * unit ≤ 1
  space : val V (digits s) ^ 3 ≤ d * unit

namespace Scale

variable (K : Scale V s d k)

abbrev room : Room V d where
  α := Tri
  space := digits s ×ˢ digits s ×ˢ digits s
  unit := K.unit
  pos := K.pos
  bound := by rw [val_prod, val_prod, ← mul_assoc, ← sq, ← pow_succ]; exact K.space

lemma point {i l} (hs : fits s l = true) (hi : i ∈ l) : K.room.Pays {pt i} k := by
  rw [fits, List.all_eq_true] at hs
  have h := hs i hi
  simp only [Bool.and_eq_true] at h
  exact ⟨Set.singleton_subset_iff.mpr ⟨h.1.1,h.1.2,h.2⟩,
    K.one.trans (one_le_val V (Set.mem_singleton _))⟩

end Scale
end Shannon.Five

/-!
## Full and punctured alphabets

We take ordinary vectors over ZMod 5 in both applications. In the punctured
case the code on nonzero letters is mapped into the same vector space.
-/

namespace Shannon

/-- Three-term progressions in 𝔽₅, including the constant progressions. -/
def P5 : Weak (ZMod 5) := fun x y z => x + z = y + y

/-- The restriction of the same relation to nonzero letters. -/
def P5nz : Weak {x : ZMod 5 // x ≠ 0} := fun x y z => P5 x.val y.val z.val

namespace Five
open Tensor

def nz (i : F) : Bool := i != 0
def full (_ : F) : Bool := true

lemma nz_set : digits nz = {i : F | i ≠ 0} := by ext; simp [digits,nz]
lemma full_set : digits full = Set.univ := by ext; simp [digits,full]

lemma exact_nz : ∃ (T : Graph) (V : Global T), val V (digits nz) = capacity P5nz := by
  rw [nz_set]
  have h : {i : F | i ≠ 0}.Nonempty := ⟨1,by decide⟩
  obtain ⟨V⟩ := global_exists (graph _ h)
  refine ⟨_, V, ?_⟩
  rw [val, dite_eq_left h]
  exact V.exact_unweighted fun _ => rfl

lemma exact_full : ∃ (T : Graph) (V : Global T), val V (digits full) = capacity P5 := by
  rw [full_set]
  let T : Graph := ⟨⟨F,P5,fun _ => rfl,fun _ => 1⟩,0,zero_lt_one⟩
  obtain ⟨V⟩ := global_exists T
  refine ⟨T, V, ?_⟩
  rw [val, dite_eq_left Set.univ_nonempty]
  have h : V.val T = capacity P5 := V.exact_unweighted fun _ => rfl
  rw [← h]
  exact le_antisymm
    (V.transport _ _ ⟨fun i => i.val, fun _ _ _ he => he, fun _ => rfl⟩)
    (V.transport _ _ ⟨fun i => ⟨i,trivial⟩, fun _ _ _ he => he, fun _ => rfl⟩)

/-- Give a block of three digits a budget of d units. This also covers
the line price in a punctured cube when p times the square of the
proposed rate is at most d. -/
lemma scale {T : Graph} (V : Global T) {s : F → Bool} (hs : (digits s).Nonempty)
    {z : ℝ} (h : val V (digits s) ≤ z) (d k p : ℕ) (hd : 0 < d)
    (hk : k * z ^ 3 ≤ d) (hp : p * z ^ 2 ≤ d) :
    ∃ K : Scale V s d k, p * K.unit ≤ val V (digits s) := by
  have hu := val_pos V hs
  have hd' : (0:ℝ) < d := by positivity
  let t := val V (digits s)
  have he : (d : ℝ) * (t^3 / d) = t^3 := mul_div_cancel₀ _ hd'.ne'
  refine ⟨⟨t^3/d, div_pos (pow_pos hu _) hd', ?_, he.ge⟩, ?_⟩
  · rw [← mul_div_assoc, div_le_one hd']
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h _) (Nat.cast_nonneg k)).trans hk
  · change (p : ℝ) * (t^3/d) ≤ t
    rw [← mul_div_assoc, div_le_iff₀ hd', pow_succ, ← mul_assoc, mul_comm t]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h _) (Nat.cast_nonneg p)).trans hp) hu.le

/-!
## From codes to progression-free sets

Use a map from a finite nonempty alphabet into the field. The two
applications are the identity and the inclusion of the nonzero elements.
The same argument applies to any choice of allowed digits.
-/

open Filter Topology

variable {α : Type} (f : α → F)

/-- The largest code in each dimension has the Roth number of the ambient cube. -/
lemma roth {n : ℕ} (s : Finset (Fin n → F)) (hs : ∀ x, x ∈ s ↔ ∀ i, x i ∈ Set.range f) :
    sSup (codeSizes (fun x y z => P5 (f x) (f y) (f z)) n) = addRothNumber s := by
  classical
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨t,ht,hc,h⟩ := addRothNumber_spec s
    choose g hg using fun (x : t) i => (hs x).mp (ht x.property) i
    refine ⟨t,inferInstance,g,?_,by rw [Fintype.card_coe, hc]⟩
    intro x y z hz
    have he : x.val + z.val = y.val + y.val := by
      funext i
      simpa only [P5,hg,Pi.add_apply] using hz i
    exact ⟨Subtype.ext (h x.2 y.2 z.2 he),
      (Subtype.ext (h z.2 y.2 x.2 ((add_comm _ _).trans he))).symm⟩
  · rintro _ ⟨ι,fi,w,hw,rfl⟩
    let g i := f ∘ w i
    have hg : IsCode P5 g := hw
    have hi := hg.injective (fun _ => rfl)
    have h : ThreeAPFree (Set.range g) := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _ ⟨k,rfl⟩ he
      exact congrArg g (hg i j k (fun t => congrFun he t)).1
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_range_of_injective hi,
      Set.ncard_eq_toFinset_card]
    apply ThreeAPFree.le_addRothNumber
    · simpa using h
    · intro x hx
      simp at hx
      obtain ⟨i,rfl⟩ := hx
      exact (hs _).mpr fun _ => ⟨_,rfl⟩

lemma growth [Nonempty α] [Fintype α] (s : (n : ℕ) → Finset (Fin n → F))
    (hs : ∀ n x, x ∈ s n ↔ ∀ i, x i ∈ Set.range f) :
    Tendsto (fun n => (addRothNumber (s n) : ℝ) ^ (n⁻¹ : ℝ)) atTop
      (𝓝 (capacity (fun x y z => P5 (f x) (f y) (f z)))) := by
  refine (code_rate_tendsto (H := fun x y z => P5 (f x) (f y) (f z)) (fun _ => rfl)).congr ?_
  intro n
  rw [roth f (s n) (hs n)]

lemma large {b c : ℝ} (hb : 0 ≤ b) (h : b < c) {s : (n : ℕ) → Finset (Fin n → F)}
    (t : Tendsto (fun n => (addRothNumber (s n) : ℝ) ^ (n⁻¹ : ℝ)) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, ∃ a : Set (Fin n → F), ThreeAPFree a ∧ a ⊆ s n ∧ b^n < a.ncard := by
  filter_upwards [eventually_gt_atTop 0,t.eventually (lt_mem_nhds h)] with n hn he
  obtain ⟨a,ha,hc,hf⟩ := addRothNumber_spec (s n)
  refine ⟨a,hf,ha,?_⟩
  rw [Set.ncard_coe_finset, hc]
  have hh := pow_lt_pow_left₀ he hb hn.ne'
  rwa [Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at hh

end Five
end Shannon
