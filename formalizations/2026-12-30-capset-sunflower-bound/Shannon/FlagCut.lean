module

public import Shannon.ActiveBase

@[expose] public section

/-!
# Choosing a row in a binary flag system

A hit on the lower space permits a cut. On a miss of the upper
space we can try again. No edge joins these two sets of flags.
-/

noncomputable section
namespace Shannon.Layer.Active
open Tensor Flags
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false

variable {E β : Type} [AddCommGroup E] [Module F E] [Finite E] {G : Model β}
  {L : β → Flag E} {s : Finset β} {w : β → ℝ} {d : ℕ}

def den (d : ℕ) : ℝ := 1-1/2^(d+1)

lemma den_pos (d : ℕ) : 0 < den d :=
  sub_pos.mpr ((div_lt_one (by positivity : (0:ℝ) < 2^(d+1))).mpr
    (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero d)))

def front (a : Form E) (X : Flag E) : Prop := hit a X.1
def missed (a : Form E) (X : Flag E) : Prop := ¬hit a X.2

theorem System.row (h : System (d+1) G L s) {q y : ℝ}
    (hp : 0 < ∑ i ∈ s, w i) (hy : q < y) :
    ∃ a : Form E, keep L s (missed a) ⊂ s ∧
      q / den (d+1) * (∑ i ∈ s, w i) ≤
        y / den d * (∑ i ∈ keep L s (front a), w i) +
        q / den (d+1) * (∑ i ∈ keep L s (missed a), w i) := by
  let A := y / den d
  let B := q / den (d+1)
  have av : B * ∑ i ∈ s, w i <
      𝔼 a, (A * ∑ i ∈ keep L s (front a), w i + B * ∑ i ∈ keep L s (missed a), w i) := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect,
      mass_mean w L s front (fun _ hi => prob_hit (h.dims hi).2.1),
      mass_mean w L s missed (fun _ hi => prob_miss (h.dims hi).2.2)]
    have ha : A * den d = y := div_mul_cancel₀ _ (den_pos _).ne'
    have hb : B * den (d+1) = q := div_mul_cancel₀ _ (den_pos _).ne'
    unfold den at ha hb
    rw [← mul_assoc A,ha,← mul_assoc B,← add_mul]
    exact mul_lt_mul_of_pos_right (by linarith) hp
  obtain ⟨a,_,ha⟩ := Finset.exists_lt_of_lt_expect Finset.univ_nonempty av
  refine ⟨a,⟨subset _ _ _,fun e => ?_⟩,ha.le⟩
  have ey := Finset.Subset.antisymm (subset _ _ _) e
  have ex : keep L s (front a) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
    obtain ⟨hi,hx⟩ := kept.mp hi
    exact (kept.mp (e hi)).2 ((show hit a (L i).1 from hx).mono (h.dims hi).1)
  rw [ex,ey,Finset.sum_empty,mul_zero,zero_add] at ha
  exact lt_irrefl _ ha

theorem System.separate (h : System d G L s) {a : Form E} {i j k : β}
    (e : G.H i j k)
    (hi : i ∈ keep L s (front a) ∨ i ∈ keep L s (missed a))
    (hj : j ∈ keep L s (front a) ∨ j ∈ keep L s (missed a))
    (hk : k ∈ keep L s (front a) ∨ k ∈ keep L s (missed a)) :
    (i ∈ keep L s (front a) ∧ j ∈ keep L s (front a) ∧ k ∈ keep L s (front a)) ∨
    (i ∈ keep L s (missed a) ∧ j ∈ keep L s (missed a) ∧ k ∈ keep L s (missed a)) := by
  let X := keep L s (front a)
  let Y := keep L s (missed a)
  have mem {i} (p : i ∈ X ∨ i ∈ Y) : i ∈ s :=
    p.elim (subset _ _ _ ·) (subset _ _ _ ·)
  have uniform {i j k} (e : Edge (L i) (L j) (L k))
      (hi : i ∈ X ∨ i ∈ Y) (hj : j ∈ X ∨ j ∈ Y) (hk : k ∈ X ∨ k ∈ Y) :
      (i ∈ X ∧ j ∈ X ∧ k ∈ X) ∨ (i ∈ Y ∧ j ∈ Y ∧ k ∈ Y) := by
    have no {i j k} (e : Edge (L i) (L j) (L k)) (p : i ∈ Y) (q : j ∈ X) :=
      (kept.mp p).2 ((show hit a (L j).1 from (kept.mp q).2).mono e.next)
    have := no e
    have := no e.rotate
    have := no e.rotate.rotate
    grind only
  rcases h.edges (mem hi) (mem hj) (mem hk) e with ⟨rfl,rfl⟩|g|g
  · exact hi.imp (fun p => ⟨p,p,p⟩) (fun p => ⟨p,p,p⟩)
  · exact uniform g hi hj hk
  · exact (uniform g hi hk hj).imp (fun p => ⟨p.1,p.2.2,p.2.1⟩) (fun p => ⟨p.1,p.2.2,p.2.1⟩)

end Shannon.Layer.Active
