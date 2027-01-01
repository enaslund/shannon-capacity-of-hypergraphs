module

public import CompleteGraph.Ordered

@[expose] public section

/-!
# A finite construction from a uniform family

At each step a choice of a set in each block specifies the new maximum
letters. The remaining positions carry independent rows of the old code.
This gives the exact length and number of words before taking any roots.
-/

noncomputable section
namespace Shannon.Complete

namespace Blocks

variable {d r n m : ℕ} {ι κ : Type}

def topBit (x : Fin (n+1)) : Fin 2 := if x.val = n then 1 else 0

lemma project {x y z : Fin (n+1)} (h : O (n+1) x y z) :
    S2 (topBit x) (topBit y) (topBit z) := by
  unfold O at h
  unfold S2 topBit
  split_ifs <;> simp <;> omega

variable {A : ι → Set (Fin d)} (hu : ∀ i, (A i).ncard = r)

def places (i : ι) : {j : Fin d // j ∉ A i} ≃ Fin (d-r) := by
  classical
  apply Fintype.equivFinOfCardEq
  change Fintype.card ↥(A i)ᶜ = _
  rw [Set.fintypeCard_eq_ncard,Set.ncard_compl,hu]
  simp

open Classical in
def fill (i : ι) (y : Fin (d-r) → Fin n) (c : Fin d) : Fin (n+1) :=
  if h : c ∈ A i then Fin.last n else (y (places hu i ⟨c,h⟩)).castSucc

lemma read (i : ι) (y : Fin (d-r) → Fin n) (c : Fin d) :
    topBit (fill hu i y c) = incidence (A i) c := by
  classical
  by_cases h : c ∈ A i
  · simp [fill,topBit,h,incidence]
  · simp [fill,topBit,h,incidence,ne_of_lt]

lemma recover (i : ι) (y : Fin (d-r) → Fin n) (j : Fin (d-r)) :
    fill hu i y ((places hu i).symm j).val = (y j).castSucc := by
  simp [fill,((places hu i).symm j).property]

variable (w : κ → Fin m → Fin n)

/-- Block j selects the support of its new maximum using a j.
The other letters are filled by d−r independently chosen old words. -/
def extend (x : (Fin m → ι) × (Fin (d-r) → κ)) (u : Fin (m*d)) : Fin (n+1) :=
  let c := finProdFinEquiv.symm u
  fill hu (x.1 c.1) (fun j => w (x.2 j) c.1) c.2

lemma extend_at (x : (Fin m → ι) × (Fin (d-r) → κ)) (u : Fin m) (v : Fin d) :
    extend hu w x (finProdFinEquiv (u,v)) =
      fill hu (x.1 u) (fun j => w (x.2 j) u) v := by
  simp [extend]

lemma step (hA : SunflowerFree A) (hw : IsCode (O n) w) :
    IsCode (O (n+1)) (extend hu w) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩ h
  have hh (u : Fin m) (v : Fin d) :
      O (n+1) (fill hu (a u) (fun j => w (x j) u) v)
        (fill hu (b u) (fun j => w (y j) u) v) (fill hu (c u) (fun j => w (z j) u) v) := by
    simpa only [extend_at] using h (finProdFinEquiv (u,v))
  have eq (u : Fin m) := uniform_code hA hu (a u) (b u) (c u) fun v => by
    simpa only [read] using project (hh u v)
  obtain rfl : a = b := funext fun u => (eq u).1
  obtain rfl : a = c := funext fun u => (eq u).2
  have inner (j : Fin (d-r)) := hw (x j) (y j) (z j) fun u => by
    have hc := hh u ((places hu (a u)).symm j).val
    rw [recover,recover,recover] at hc
    simpa [O] using hc
  obtain rfl : x = y := funext fun j => (inner j).1
  obtain rfl : x = z := funext fun j => (inner j).2
  exact ⟨rfl,rfl⟩

/-- Number of independent choices of a set after j rounds. -/
def choices (d r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => d^j + (d-r)*choices d r j

lemma balance (h : r ≤ d) (j : ℕ) : r*choices d r j + (d-r)^j = d^j := by
  induction j with
  | zero => simp [choices]
  | succ j ih =>
    rw [choices,pow_succ,pow_succ]
    calc
      _ = r*d^j + (d-r)*(r*choices d r j + (d-r)^j) := by ring
      _ = d^j*d := by rw [ih,← add_mul,Nat.add_sub_of_le h,mul_comm]

lemma choices_eq (hr : 0 < r) (h : r ≤ d) (j : ℕ) :
    choices d r j = (d^j - (d-r)^j)/r := by
  conv_rhs => rw [← balance h j, Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hr]

include hu in
theorem construct [Fintype ι] (hA : SunflowerFree A) (j : ℕ) :
    ∃ (κ : Type) (f : Fintype κ) (v : κ → Fin (d^j) → Fin (j+1)),
      IsCode (O (j+1)) v ∧ @Fintype.card κ f = (Fintype.card ι)^(choices d r j) := by
  induction j with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ _ => 0,?_,by simp [choices]⟩
    exact fun _ _ _ _ => ⟨Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  | succ j ih =>
    obtain ⟨κ,f,v,hv,ec⟩ := ih
    rw [pow_succ d]
    refine ⟨_,inferInstance,extend hu v,step hu v hA hv,?_⟩
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin,ec,choices,pow_add,← pow_mul,mul_comm (choices _ _ _)]

end Blocks

/-- A uniform family of M sets gives an ordered code of length d^j and
exact size M^((d^j−(d−r)^j)/r). It works for the complete relation as well. -/
theorem family_code {d r : ℕ} {ι : Type} [Fintype ι] {A : ι → Set (Fin d)}
    (hA : SunflowerFree A) (hu : ∀ i, (A i).ncard = r)
    (hr : 0 < r) (h : r ≤ d) (j : ℕ) :
    ∃ (κ : Type) (f : Fintype κ) (v : κ → Fin (d^j) → Fin (j+1)),
      IsCode (O (j+1)) v ∧ IsCode (K (j+1)) v ∧
      @Fintype.card κ f = (Fintype.card ι)^((d^j - (d-r)^j)/r) := by
  obtain ⟨κ,f,v,hv,ec⟩ := Blocks.construct hu hA j
  rw [Blocks.choices_eq hr h] at ec
  exact ⟨κ,f,v,hv,fun x y z t => hv _ _ _ fun c => K_to_O (t c),ec⟩

end Shannon.Complete
