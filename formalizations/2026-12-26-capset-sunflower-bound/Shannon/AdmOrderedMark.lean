module

public import Shannon.AdmRegister
public import Shannon.AdmValCost
public import Shannon.OneMarkRate

@[expose] public section

/-!
# Adding a signed contact to an ordered mark

An estimate on the zero face of the even graph extends to all four
letters by paying a unit signed contact. This is the Q15 operation.
-/

namespace Shannon.Adm.OrderedMark
open Tensor Region Shannon.Adm.Partition
open AdmVal (Budget)

private def tags : ℕ → List (Corner × Sign)
  | 0 => [(0,0),(0,1),(0,2)]
  | 1 => [(1,0),(1,1),(1,2)]
  | 2 => [(2,0)]
  | 3 => [(3,1)]
  | _ => []

private def shape : Tree :=
  .pair true 0 (.leaf 3) (.quad 0 (.leaf 0) (.leaf 1) (.leaf 2) (.leaf 4))

private theorem checked : shape.check tags (together evenRel (Ak 2)) = true := by
  decide +kernel

variable {V : Global adm} {v : Tr ℝ} {z m p u : ℝ}

noncomputable section

private def values (z m p u : ℝ) (v : Tr ℝ) : ℕ → ℝ
  | 0 => z
  | 1 => m
  | 2 => p*v.a
  | 3 => u*v.b
  | _ => 0

/-- Use every signed tag on the two ordinary letters, only tag zero
on the first mark and only tag one on the second mark. -/
theorem physical (hv : unit V (vec v))
    (hz : 0 ≤ z) (hm : 0 ≤ m) (hp : 0 ≤ p) (hu : 0 ≤ u) :
    S V (u*v.b) (K V z m (p*v.a) 0) ≤ K V z m p u := by
  let w : Corner → ℝ := ![z,m,p,u]
  let D := cross (ground evenModel w) (ground Target.signed (vec v))
  have hw : Nonneg w := by intro i; fin_cases i <;> assumption
  have pay : Budget V D (K V z m p u) := by
    have h := (Budget.model V evenModel hw).pair (Budget.model V Target.signed hv.1)
    rw [hv.2,mul_one] at h
    exact h
  have all := (whole Target.signed V hv.1 hv.2).2
  have inputs (i : ℕ) : Covers V D id (tags i) (values z m p u v i) := by
    match i with
    | 0 =>
      rw [values,← mul_one z]
      refine cross_can (Can.point (x := 0) (p := fun j => j = 0) rfl hz rfl :
        Can V (ground evenModel w) _ z) all ?_
      rintro _ k rfl _
      fin_cases k <;> decide
    | 1 =>
      rw [values,← mul_one m]
      refine cross_can (Can.point (x := 1) (p := fun j => j = 1) rfl hm rfl :
        Can V (ground evenModel w) _ m) all ?_
      rintro _ k rfl _
      fin_cases k <;> decide
    | 2 => exact Can.point (x := (2,0)) (by decide) (mul_nonneg hp (hv.1 0)) rfl
    | 3 => exact Can.point (x := (3,1)) (by decide) (mul_nonneg hu (hv.1 1)) rfl
    | _+4 => exact Can.zero
  have pr : Projects D (together evenRel (Ak 2)) id := fun _ _ _ h => h
  exact pay.bound (Tree.sound _ _ (exact_honest V) pr inputs shape checked)

/-- Any through-vertex form may supply the face row. The last coefficient
drops out because the second marked weight in the inner region is zero. -/
theorem through {r : Tr ℝ} (hr : Through V r) (hv : unit V (vec v)) :
    Through V ⟨r.a,r.b*v.a,lam V*v.b⟩ := by
  intro z m p u hz hm hp hu
  have h := physical hv hz hm hp hu
  have e := hr z m (p*v.a) 0 hz hm (mul_nonneg hp (hv.1 0)) le_rfl
  have k : 0 ≤ K V z m (p*v.a) 0 := evenModel.nonneg V _
  have g := (S_est V (mul_nonneg hu (show 0 ≤ v.b from hv.1 1)) k).trans h
  change z + r.a*m + r.b*v.a*p + lam V*v.b*u ≤ _
  linarith only [e,g]

end

def attach (t : Term) (r v : Tr Term) : Tr Term :=
  ⟨r.a,mul r.b v.a,mul t v.b⟩

theorem attach_ok {y : ℕ → ℝ} {t : Term} {r v : Tr Term}
    (ht : OK y t (lam V)) (hr : Edge V y r) (hv : Duo V y v) :
    Edge V y (attach t r v) := by
  obtain ⟨a,ha,ea⟩ := hr
  obtain ⟨b,hb,eb⟩ := hv
  exact ⟨⟨a.a,a.b*b.a,lam V*b.b⟩,⟨ha.1,mul_ok ha.2.1 hb.1,mul_ok ht hb.2.1⟩,through ea eb⟩

def q15 (s : Book) (r : Tr Term) (key : ℕ) : Entry :=
  .edge (attach (atVar s.hints 0) r (s.aux (key + 1)))

theorem q15_ok {y : ℕ → ℝ} {s : Book} {f : AdmCircuit.Family} {r : Tr Term}
    (h : Live V s y f) (hr : Edge V y r) (w : World) (key : ℕ) :
    Right V y w (q15 s r key) :=
  attach_ok h.lam hr (h.aux (key+1))

/-- In particular the library's fixed 1/16 estimate immediately gives
a two-mark form for every signed unit contact. -/
theorem seed (hv : unit V (vec v)) :
    Through V ⟨1,1/16*v.a,lam V*v.b⟩ :=
  through (OneMark.through V) hv

end Shannon.Adm.OrderedMark
