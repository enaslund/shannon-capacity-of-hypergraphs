module

public import Shannon.FlowerGeomMask

@[expose] public section

/-!
# Products of a restriction with extra binary positions

Keep the low bits in an arbitrary unweighted restriction. The upper
bits carry independent positive weights. The bound on a mask certifies
that these two projections together recover every position.
-/

noncomputable section
namespace Shannon.Flower.Mask
open Tensor Target Region
open scoped NNReal

variable {T : Graph} {V : Global T} {w u : ℕ → ℝ} {a r : ℝ} {l b : List ℕ}

def unit (_ : ℕ) : ℝ := 1

def block (b : List ℕ) (hb : b ≠ []) : Graph :=
  ⟨⟨Fin b.length,fun x y z => Reads (b.get x) (b.get y) (b.get z),
      fun _ => ⟨rfl,rfl⟩,fun _ => 1⟩,
    ⟨⟨0,List.length_pos_iff.mpr hb⟩,one_pos⟩⟩

lemma bounds (V : Global T) (hb : b ≠ []) :
    1 ≤ V.val (block b hb) ∧ V.val (block b hb) ≤ b.length := by
  constructor
  · simpa [block] using V.singleton (block b hb) ⟨0,List.length_pos_iff.mpr hb⟩
  · refine (V.bounds _).2.trans ?_
    change (∑ _ : Fin b.length, ((1 : ℝ≥0) : ℝ)) ≤ _
    simp

lemma whole (V : Global T) (hb : b ≠ []) : Pay V unit b (V.val (block b hb)) :=
  ⟨V.pos _,_,le_rfl,⟨b.get,b.get_mem,fun _ _ _ h => h,fun _ => by simp [host,unit,block]⟩⟩

private def pick (b : List ℕ) (hb : b ≠ []) (x : ℕ) : Fin b.length :=
  if hx : x ∈ b then ⟨b.idxOf x,List.idxOf_lt_length_iff.mpr hx⟩
  else ⟨0,List.length_pos_iff.mpr hb⟩

private lemma pick_get (hb : b ≠ []) {x} (hx : x ∈ b) : b.get (pick b hb x) = x := by
  rw [pick,dite_eq_left hx,List.get_eq_getElem]
  exact List.getElem_idxOf _

lemma Pay.bound (h : Pay V unit b a) (hb : b ≠ []) : a ≤ V.val (block b hb) := by
  apply Has.bound h _ (pick b hb)
  · intro x y z hx hy hz
    change Reads (b.get _) (b.get _) (b.get _) → Reads x y z
    rw [pick_get hb hx,pick_get hb hy,pick_get hb hz]
    exact id
  · simp [block,host,unit]

/-- Add fixed bits to each word. The mask m removes the added bits. -/
lemma Pay.lift (h : Pay V w l a) (m c : ℕ) (hr : 0 < r)
    (hm : ∀ x ∈ l, (x ||| c) &&& m = x)
    (hw : ∀ x ∈ l, u (x ||| c) = r * w x) :
    Pay V u (l.map (· ||| c)) (r*a) := by
  refine Has.scaled h hr (· ||| c) (fun _ hx => List.mem_map_of_mem hx) ?_ hw
  intro x y z hx hy hz e
  have h := Reads.mask e m
  rwa [hm x hx,hm y hy,hm z hz] at h

/-- Low bits plus the binary product suffice to detect every weak tuple. -/
private lemma join {m n x y z : ℕ} (hx : x < 2^n) (hy : y < 2^n) (hz : z < 2^n)
    (lo : Reads (x % 2^m) (y % 2^m) (z % 2^m))
    (hi : ∀ j ∈ Finset.Ico m n, S2 (if x.testBit j then 0 else 1)
      (if y.testBit j then 0 else 1) (if z.testBit j then 0 else 1)) :
    Reads x y z := by
  have E (j : ℕ) : (x ||| y).testBit j = (y ||| z).testBit j ∧
      (y ||| z).testBit j = (z ||| x).testBit j := by
    by_cases hj : j < m
    · have eq {u v : ℕ} (h : u=v) := congrArg (fun a : ℕ => a.testBit j) h
      simpa only [Nat.testBit_or,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and]
        using And.intro (eq lo.1) (eq lo.2)
    by_cases hn : j < n
    · have e := hi j (Finset.mem_Ico.mpr ⟨le_of_not_gt hj,hn⟩)
      simp only [Nat.testBit_or]
      generalize x.testBit j = a, y.testBit j = b, z.testBit j = c at e ⊢
      cases a <;> cases b <;> cases c <;> revert e <;> unfold S2 <;> decide
    · have hp := Nat.pow_le_pow_right (n := 2) (by decide) (le_of_not_gt hn)
      simp only [Nat.testBit_or,Nat.testBit_lt_two_pow (hx.trans_le hp),
        Nat.testBit_lt_two_pow (hy.trans_le hp),Nat.testBit_lt_two_pow (hz.trans_le hp),and_self]
  exact ⟨Nat.eq_of_testBit_eq fun i => (E i).1,Nat.eq_of_testBit_eq fun i => (E i).2⟩

def digits (v : ℕ → ℝ) (m n x : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico m n, if x.testBit j then v j else 1

def cost (V : Global T) (v : ℕ → ℝ) (m n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico m n, S V (v j) 1

theorem Pay.product (h : Pay V w l a) (hb : b ≠ []) (m n : ℕ) (v : ℕ → ℝ) (hv : ∀ j, 0 < v j)
    (hl : ∀ x ∈ l, x < 2^n ∧ x % 2^m ∈ b)
    (hw : ∀ x ∈ l, w x = digits v m n x) :
    a ≤ V.val (block b hb) * cost V v m n := by
  let J := Finset.Ico m n
  let D (x : ℕ) := J.filter fun j => x.testBit j
  have sub (x) : D x ⊆ J := Finset.filter_subset _ _
  obtain ⟨G,hG,f,hr,hm⟩ := Schedule.cube V v hv J
  have eq : cost V v m n = V.val G := by rw [hG,← section_one]; rfl
  let B := block b hb
  let g : ℕ → (Signed.product B G).val.Letter := fun x => (pick b hb (x % 2^m),f (D x))
  rw [eq,← V.multiply B G (Signed.product B G) rfl]
  apply Has.bound h _ g
  · intro x y z hx hy hz e
    refine join (m := m) (hl x hx).1 (hl y hy).1 (hl z hz).1 ?_ ?_
    · have he : Reads (b.get (pick b hb (x % 2^m))) (b.get (pick b hb (y % 2^m)))
          (b.get (pick b hb (z % 2^m))) := e.1
      rwa [pick_get hb (hl x hx).2,pick_get hb (hl y hy).2,pick_get hb (hl z hz).2] at he
    · intro j hj
      have hj' : j ∈ J := hj
      simpa [Schedule.bit,D,hj'] using hr _ _ _ (sub x) (sub y) (sub z) e.2 j
  · intro x hx
    change ((1 * G.val.mass (f (D x)) : ℝ≥0) : ℝ) = w x
    rw [one_mul,hm _ (sub _),hw x hx]
    exact Finset.prod_filter _ _

theorem Pay.cube (h : Pay V w l a) (n : ℕ) (v : ℕ → ℝ) (hv : ∀ j, 0 < v j)
    (hl : ∀ x ∈ l, x < 2^n) (hw : ∀ x ∈ l, w x = digits v 0 n x) :
    a ≤ cost V v 0 n := by
  have hb : [0] ≠ ([] : List ℕ) := by decide
  have e := bounds V hb
  have he : V.val (block [0] hb) = 1 := le_antisymm (by simpa using e.2) e.1
  simpa only [he,one_mul] using
    h.product hb 0 n v hv (fun x hx => ⟨hl x hx,by simp [Nat.mod_one]⟩) hw

end Shannon.Flower.Mask
