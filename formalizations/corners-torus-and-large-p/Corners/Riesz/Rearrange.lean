module

public import Corners.Riesz.Overlap

/-!
# Rearrangement for bounded measurable sets

Among triples with at least the original sum volume take one nearly
minimizing the total excess over the three balls. No direction can then
give a substantial improvement. Averaging over translations forces all
three excesses to be small.
-/

@[expose] public section
noncomputable section
namespace Corners.Riesz
open Set MeasureTheory Ball

variable {n d : ℕ} {R r s t δ : ℝ}

structure Fits (A : Set (Vec d)) (r R : ℝ) : Prop where
  meas : MeasurableSet A
  bound : A ⊆ disk _ R
  target : disk d r ⊆ disk _ R
  eq : volume.real A = vol d r

variable {A B C : Set (Vec d)}

lemma Fits.reg (h : Fits A r R) : Region A := ball.sub h.meas h.bound

lemma Fits.center {A : Set (Vec (n+1))} (h : Fits A r R) (hr : 0 ≤ R) (a : Axis n) :
    Fits (a.center A) r R :=
  ⟨a.center_meas h.meas,a.center_bound hr h.bound,h.target,
    (congrArg ENNReal.toReal (a.center_volume h.meas h.bound)).trans h.eq⟩

def excess (A : Set (Vec d)) (r : ℝ) := volume.real (A \ disk _ r)

lemma Fits.small (h : Fits A r R) (hd : 0 < δ)
    (hc : ∀ w, volume.real (hit A (disk _ r) w) ≤ δ^2 / (1+vol d (2*R))) :
    excess A r ≤ δ := by
  have hv : 0 ≤ vol d (2*R) := measureReal_nonneg
  have a := average h.meas disk_meas h.bound h.target h.eq (by positivity) hc
  unfold excess
  have k : δ^2 / (1+vol d (2*R)) * vol d (2*R) ≤ δ^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith [a.trans k]

lemma compare (ha : Fits A r R) (hb : Fits B s R) (hc : Fits C t R)
    (ea : excess A r ≤ δ) (eb : excess B s ≤ δ) (ec : excess C t ≤ δ) :
    volume.real (sumsIn A B C) ≤ volume.real (sumsIn (disk d r) (disk d s) (disk d t))
      + 3 * δ * vol d R := by
  let D := disk d R
  let K := sumsIn (disk d r) (disk d s) (disk d t)
  let X := (A \ disk d r) ×ˢ D
  let Y := D ×ˢ (B \ disk d s)
  let Z := left D (C \ disk d t)
  have h : sumsIn A B C ⊆ K ∪ ((X ∪ Y) ∪ Z) := by
    rintro ⟨x,y⟩ ⟨a,b,c⟩
    by_cases u : x ∈ disk d r
    · by_cases v : y ∈ disk d s
      · by_cases w : x+y ∈ disk d t
        · exact Or.inl ⟨u,v,w⟩
        · exact Or.inr (Or.inr ⟨ha.bound a,c,w⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨ha.bound a,b,v⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨⟨a,u⟩,hb.bound b⟩))
  have k : Region K := ball.tri ball disk_meas
  have x : Region X := (ha.reg.diff disk_meas).prod ball
  have y : Region Y := ball.prod (hb.reg.diff disk_meas)
  have z : Region Z := ball.left (hc.reg.diff disk_meas)
  apply (measureReal_mono h (k.union ((x.union y).union z)).fin).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add le_rfl
  apply ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)).trans
  rw [show volume.real X = excess A r * vol d R from mass_prod _ _,
      show volume.real Y = vol d R * excess B s from mass_prod _ _,
      show volume.real Z = vol d R * excess C t from mass_left ball (hc.reg.diff disk_meas)]
  have hv : 0 ≤ vol d R := measureReal_nonneg
  nlinarith [mul_le_mul_of_nonneg_right ea hv,mul_le_mul_of_nonneg_right eb hv,
    mul_le_mul_of_nonneg_right ec hv]

theorem rearrange {A B C : Set (Vec (n+1))} (hr : 0 ≤ R)
    (ha : Fits A r R) (hb : Fits B s R) (hc : Fits C t R) :
    volume.real (sumsIn A B C) ≤
      volume.real (sumsIn (disk (n+1) r) (disk (n+1) s) (disk (n+1) t)) := by
  apply le_of_forall_pos_le_add
  intro ε he
  let δ := ε / (1+3*vol (n+1) R)
  let c := δ^2 / (1+vol (n+1) (2*R))
  have hv : 0 ≤ vol (n+1) R := measureReal_nonneg
  have hv' : 0 ≤ vol (n+1) (2*R) := measureReal_nonneg
  have hd : 0 < δ := by unfold δ; positivity
  have hp : 0 < c := by unfold c; positivity
  let L := {l | ∃ X Y Z : Set (Vec (n+1)), Fits X r R ∧ Fits Y s R ∧ Fits Z t R ∧
    volume (sumsIn A B C) ≤ volume (sumsIn X Y Z) ∧ l = excess X r + excess Y s + excess Z t}
  have ne : L.Nonempty := ⟨_,A,B,C,ha,hb,hc,le_rfl,rfl⟩
  have bd : BddBelow L := by
    refine ⟨0,?_⟩
    rintro _ ⟨X,Y,Z,_,_,_,_,rfl⟩
    exact add_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg
  obtain ⟨_,⟨X,Y,Z,hx,hy,hz,e,rfl⟩,l⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right (sInf L) hp)
  have all (w : Vec (n+1)) :
      volume.real (hit X (disk _ r) w) + volume.real (hit Y (disk _ s) w)
        + volume.real (hit Z (disk _ t) w) ≤ c := by
    obtain ⟨a,hw⟩ := align w
    have b := csInf_le bd (show excess (a.center X) r + excess (a.center Y) s +
        excess (a.center Z) t ∈ L from
      ⟨_,_,_,hx.center hr a,hy.center hr a,hz.center hr a,
        e.trans (a.center_triples hr hx.meas hy.meas hz.meas hx.bound hy.bound hz.bound),rfl⟩)
    unfold excess at l b
    linarith only [l,b,a.excess hx.meas hx.bound r hw,a.excess hy.meas hy.bound s hw,
      a.excess hz.meas hz.bound t hw]
  apply (ENNReal.toReal_mono (hx.reg.tri hy.reg hz.meas).fin e).trans
  refine (compare hx hy hz (hx.small hd ?_) (hy.small hd ?_) (hz.small hd ?_)).trans ?_
  case refine_4 =>
    apply add_le_add le_rfl
    unfold δ
    field_simp
    linarith
  all_goals
    intro w
    have u := all w
    change _ ≤ c
    have nx : 0 ≤ volume.real (hit X (disk _ r) w) := measureReal_nonneg
    have ny : 0 ≤ volume.real (hit Y (disk _ s) w) := measureReal_nonneg
    have nz : 0 ≤ volume.real (hit Z (disk _ t) w) := measureReal_nonneg
    linarith only [u,nx,ny,nz]

end Corners.Riesz
