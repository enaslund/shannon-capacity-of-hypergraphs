module

public import Shannon.ChainPrice
public import Shannon.ActiveLayer

@[expose] public section

/-!
# Word incidences in one residue

At the two exceptional sites the binary word either has two ones
or two zeros. These are exactly the lower and higher configurations
needed by the row tests.
-/

noncomputable section
namespace Shannon.Layer.Active.Chain
open Tensor Target Flags Axial
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [AddCommGroup E] [Module F E] [Finite E]
  {β : Type} {G : Model β} {L : β → Flag E} {s m t u : Finset β} {w : β → ℝ}
  {V : Global cap} {d j n r : ℕ} {g : ℝ}


variable {ι : Type} [Fintype ι] [DecidableEq ι] {x y z : Word ι}

def flag (x : Word ι) : Flag (ι → F) :=
  (coordinate (ones x),coordinate (Finset.univ.filter (x · ≠ 0)))

lemma flag_eq {i : ι} (h : ∀ t, x t = 2 ↔ t=i) : flag x = spaces x i := by
  unfold flag spaces
  rw [adjoin_axis]
  congr 2
  ext t
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,ones,← h]
  exact (show ∀ a : Fin 3, a ≠ 0 ↔ a = 2 ∨ a = 1 by decide) _

structure HighPair (C X Y : Flag E) : Prop where
  left : C.1 ≤ X.1
  right : C.1 ≤ Y.1
  eq : X.2 = Y.2

lemma neighbors (hx : binary x) (hy : single y) (hz : single z)
    (e : (words ι).H x y z) (he : res y = res z) :
    ((ones y).card+2 = (ones x).card ∧ (ones z).card+2 = (ones x).card ∧
        Below (flag x) (flag y) (flag z)) ∨
    ((ones y).card = (ones x).card+1 ∧ (ones z).card = (ones x).card+1 ∧
        HighPair (flag x) (flag y) (flag z)) := by
  obtain ⟨i,hi⟩ := hy
  obtain ⟨k,hk⟩ := hz
  have yi := (hi i).mpr rfl
  have zk := (hk k).mpr rfl
  have ne : i ≠ k := by
    rintro rfl
    exact hx _ ((show ∀ a b c : Fin 3, C3 a b c → b=2 → c=2 → a=2 by unfold C3; decide)
      _ _ _ (e i) yi zk)
  have agree (t : ι) (pi : t ≠ i) (pk : t ≠ k) : x t = y t ∧ y t = z t :=
    ⟨no_two _ _ _ (e t) (hx t) ((hi t).not.mpr pi) ((hk t).not.mpr pk),
      no_two _ _ _ (rot e t) ((hi t).not.mpr pi) ((hk t).not.mpr pk) (hx t)⟩
  let t := (Finset.univ.erase i).erase k
  have h' : ∑ a ∈ t, y a = ∑ a ∈ t, z a := by
    refine Finset.sum_congr rfl fun a ha => ?_
    exact (agree a (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      (Finset.mem_erase.mp ha).1).2
  have ki : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
  unfold t at h'
  rw [res,res,← Finset.add_sum_erase _ y (Finset.mem_univ i),
      ← Finset.add_sum_erase _ z (Finset.mem_univ i),
      ← Finset.add_sum_erase _ y ki,← Finset.add_sum_erase _ z ki,h',← add_assoc,
      ← add_assoc] at he
  have cases' : ∀ a b c d u v : Fin 3, C3 a b c → C3 d u v → a ≠ 2 → d ≠ 2 →
      b = 2 → v = 2 → b+u=c+v →
      (a=1 ∧ d=1 ∧ c=0 ∧ u=0) ∨ (a=0 ∧ d=0 ∧ c=1 ∧ u=1) := by
    unfold C3; decide
  rw [flag_eq hi,flag_eq hk]
  rcases cases' _ _ _ _ _ _ (e i) (e k) (hx i) (hx k) yi zk (add_right_cancel he) with
    ⟨xi,xk,zi,yk⟩|⟨xi,xk,zi,yk⟩
  · left
    have yz : ones z = ones y := by
      ext a
      by_cases ai : a=i
      · simp [ones,ai,zi,yi]
      by_cases ak : a=k
      · simp [ones,ak,zk,yk]
      simp [ones,(agree a ai ak).2]
    have yx : ones x = insert i (insert k (ones y)) := by
      ext a
      by_cases ai : a=i
      · simp [ones,ai,xi]
      by_cases ak : a=k
      · simp [ones,ak,xk]
      simp [ones,ai,ak,(agree a ai ak).1]
    have ix : i ∉ insert k (ones y) := by simp [ones,ne,yi]
    have ky : k ∉ ones y := by simp [ones,yk]
    have cr : (ones y).card+2 = (ones x).card := by
      rw [yx,Finset.card_insert_of_notMem ix,Finset.card_insert_of_notMem ky]
    refine ⟨cr,by rwa [yz],?_⟩
    unfold spaces
    rw [yz]
    refine ⟨rfl,?_,le_sup_left,le_sup_left⟩
    change adjoin (coordinate (ones y)) (axis i) ⊔ adjoin (coordinate (ones y)) (axis k) =
      coordinate (ones x)
    rw [yx,← adjoin_axis,← adjoin_axis]
    unfold adjoin
    exact le_antisymm (sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      le_sup_left) (sup_le le_sup_right (le_sup_right.trans le_sup_left))
  · right
    have yx : ones y = insert k (ones x) := by
      ext a
      by_cases ai : a=i
      · simp [ones,ai,yi,ne,xi]
      by_cases ak : a=k
      · simp [ones,ak,yk]
      simp [ones,ak,(agree a ai ak).1]
    have zx : ones z = insert i (ones x) := by
      ext a
      by_cases ai : a=i
      · simp [ones,ai,zi]
      by_cases ak : a=k
      · simp [ones,ak,zk,ne.symm,xk]
      simp [ones,ai,(agree a ai ak).1,(agree a ai ak).2]
    have ix : i ∉ ones x := by simp [ones,xi]
    have kx : k ∉ ones x := by simp [ones,xk]
    refine ⟨by rw [yx,Finset.card_insert_of_notMem kx],
      by rw [zx,Finset.card_insert_of_notMem ix],?_⟩
    unfold spaces
    rw [yx,zx,← adjoin_axis,← adjoin_axis]
    refine ⟨le_sup_left,le_sup_left,?_⟩
    simp only [adjoin_axis,Finset.insert_comm]

end Shannon.Layer.Active.Chain
