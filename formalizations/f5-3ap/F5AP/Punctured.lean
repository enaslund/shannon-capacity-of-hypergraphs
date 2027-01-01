module

public import F5AP.Order

/-!
# The period on nonzero digits

Each position consists of three nonzero digits. We extend the pivot in
both rows 21 times, then use 26 and 31 ordinary upper steps. The two
four-point tails are copies of the nonzero alphabet itself.
-/

@[expose] public section
noncomputable section
namespace Shannon.Five.Punctured
open Tensor

/-! The lists from punctured.json, read in removal order. -/

def A : List ℕ :=
  [38, 41, 106, 117, 86, 34, 69, 46, 47, 31, 114]
def C : List ℕ :=
  [32, 59, 111, 112, 124, 109, 39, 64, 119, 81, 116, 89, 107, 37, 88, 43, 68, 33, 113, 48, 61,
   87, 67, 72, 74, 92, 94, 121, 123, 57, 58, 73, 83, 96, 97, 99]
def B : List ℕ :=
  [44, 118, 108, 86, 41, 36, 71, 62, 69, 106, 82, 84, 98, 31]
def V0 : List ℕ :=
  [118, 121, 116, 44, 109, 84, 31, 86, 36, 99, 43, 64, 58, 63, 74, 111, 123, 66, 93, 117, 42,
   82, 89, 112, 32, 46, 87, 92, 98, 107, 59, 62, 72, 83, 108, 73]
def R2 : List ℕ :=
  [67, 73, 97, 117, 93, 108, 83, 112, 32, 99, 124, 44, 48, 58, 64, 71, 107, 56, 88, 96, 116, 42,
   66, 91, 106, 114, 121, 31, 36, 39, 69, 119]
def M2 : List ℕ :=
  [34, 37]
def L2 : List ℕ :=
  [38, 89, 39, 69, 63, 68, 83, 113, 33, 41, 47, 61, 106, 114, 34, 66, 73, 94, 123, 31, 36, 57,
   82, 108, 111, 121, 49, 59, 71, 81, 99, 74]
def N2 : List ℕ :=
  [88, 122]
def R1tail : List ℕ := [81, 82, 83, 84]
def R1 : List ℕ :=
  [41, 111, 117, 37, 124, 43, 58, 107, 57, 61, 62, 67, 123, 64, 91, 106, 46, 49, 87, 119, 94,
   98, 109, 122, 39, 86, 69, 71, 73, 99, 56]
def M1 : List ℕ :=
  [96]
def L1tail : List ℕ := [34, 39, 44, 49]
def L1 : List ℕ :=
  [81, 61, 86, 37, 66, 67, 62, 97, 57, 87, 99, 48, 73, 94, 69, 96, 122, 41, 42, 84, 107, 109,
   118, 31, 46, 113, 114, 117, 124, 111, 116]
def N1 : List ℕ :=
  [33]

variable {T : Graph} {V : Global T}

/-- k is the point price. At the proposed upper bound z, p = kz and
d is kz³ rounded up, all in the same units. -/
def k : ℕ := 10^48
def p : ℕ := 3303563351305440025333591073134649061540551000000
def d : ℕ := 36053540437372288142106059397502220096166452919414
def q : ℕ := 31*k+p

private lemma line (K : Scale V nz d k) (h : p*K.unit ≤ val V (digits nz))
    (l : List ℕ) (hs : fits nz l = true) (g : F → Tri)
    (hg : ∀ i, nz i = true → l.any (fun j => pt j == g i) = true)
    (hf : ∀ x y z, g x + g z = g y + g y → x + z = y + y) : K.room.Pays (pts l) p := by
  constructor
  · rintro _ ⟨i,hi,rfl⟩
    exact (K.point hs hi).sub (Set.mem_singleton _)
  · exact h.trans (val_map V g (by simpa [digits, pts, List.any_eq_true] using hg) hf)

/-- The two upper steps that follow the extended pivot. -/
def front := Mat.up q k (36*k) d
def back := Mat.up (36*k) k q d

def initial : Mat := ⟨11*k, 0, 36*k, 14*k, d⟩

def pivot : Mat :=
  let a := (Mat.extend (32*k) (2*k) (36*k) (2*k) (32*k) d)^[5] initial
  let b := (Mat.extend (32*k) (2*k) (36*k) k q d)^[5] a
  (Mat.extend q k (36*k) k q d)^[11] b

def period : Mat := (pivot.mul (back.rep 26)).mul (front.rep 31)

private lemma valid (K : Scale V nz d k) (h : p*K.unit ≤ val V (digits nz)) :
    period.Valid V := by
  have ha := K.list (l := A) (by decide +kernel) (by decide +kernel)
  have hc := K.list (l := C) (by decide +kernel) (by decide +kernel)
  have start : initial.Lower V := by
    refine ⟨rfl, ⟨⟨⟨K.room, _, _, ha, hc, checked (by decide +kernel)⟩, pts B, ?_⟩⟩⟩
    exact K.markersOfList (l := B) hc (by decide +kernel) (by decide +kernel)
  have hv := K.list (l := V0) (by decide +kernel) (by decide +kernel)
  have hr := K.list (l := R2) (by decide +kernel) (by decide +kernel)
  have hl := K.list (l := L2) (by decide +kernel) (by decide +kernel)
  have r := K.pref (l := R1) (line K h R1tail (by decide +kernel)
    (fun i => (3,1,i)) (by decide +kernel) (fun _ _ _ e => congrArg (fun u => u.2.2) e))
    (by decide +kernel) (by decide +kernel)
  have l := K.pref (l := L1) (line K h L1tail (by decide +kernel)
    (fun i => (1,i,4)) (by decide +kernel) (fun _ _ _ e => congrArg (fun u => u.2.1) e))
    (by decide +kernel) (by decide +kernel)
  have P₂ := K.upper (l := M2) hr hv (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have Q₂ := K.upper (l := N2) hv hl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have P₁ := K.upper (l := M1) r hv (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have Q₁ := K.upper (l := N1) hv l (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have H : pivot.Lower V := ((start.extend P₂ Q₂ 5).extend P₂ Q₁ 5).extend P₁ Q₁ 11
  have hf : front.Valid V := P₁.step
  have hb : back.Valid V := Q₁.step
  exact (H.valid.mul (hb.rep 26)).mul (hf.rep 31)

theorem record : 3.303563351305440025333591073134649061540551 < capacity P5nz := by
  obtain ⟨T,V,he⟩ := exact_nz
  rw [← he]
  by_contra! h
  obtain ⟨K,hp⟩ := scale V (s := nz) ⟨1,rfl⟩ h d k p
    (by decide +kernel) (by norm_num [k,d]) (by norm_num [p,d])
  exact (valid K hp).impossible 4355660152457219920360208137449368314195 (10^40)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Shannon.Five.Punctured
