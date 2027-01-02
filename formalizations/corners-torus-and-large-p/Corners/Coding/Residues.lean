module

public import Corners.Coding.Capacity
public import Mathlib.Data.ZMod.QuotientRing

/-! # Encoding many residue vectors with a bounded carry -/

@[expose] public section
noncomputable section
namespace Corners.Coding
open Finset
open scoped Classical

variable {I V W T : Type}

lemma SubProb.restrict {f : V → ℝ} (hf : SubProb f)
    (S : Set W) {g : W → V} (hg : Set.InjOn g S) :
    SubProb (S.indicator fun w => f (g w)) := by
  refine ⟨fun _ => Set.indicator_nonneg (fun _ _ => hf.nn _) _,fun t => ?_⟩
  simp only [Set.indicator, ← sum_filter]
  have h := hf.bound ((t.filter (fun i => i ∈ S)).image g)
  rwa [sum_image (fun x hx y hy => hg (mem_filter.mp hx).2 (mem_filter.mp hy).2)] at h

lemma uniform_three : SubProb (fun _ : Axis => (1:ℝ)/3) := by
  refine ⟨fun _ => by norm_num,fun s => ?_⟩
  rw [sum_const,nsmul_eq_mul]
  have h : (s.card:ℝ) ≤ 3 := by exact_mod_cast (s.card_le_univ.trans (Fintype.card_fin 3).le)
  linarith

theorem Cost.encode {X : I → T} {Y : I → V} {w : I → ℝ} (h : Cost X Y w)
    {Z : I → W} {g : W → V} {l : W → Axis} (hd : ∀ i, g (Z i) = Y i)
    (hi : Set.InjOn (fun z => (l z,g z)) (Set.range Z)) :
    Cost X Z (fun i => w i / 3) := by
  refine ⟨fun i => div_nonneg (h.1 _) (by norm_num),fun i => ?_⟩
  obtain ⟨f,hf,he⟩ := h.2 i
  refine ⟨_,(uniform_three.prod hf).restrict _ hi,fun j hj => ?_⟩
  rw [Set.indicator_of_mem (Set.mem_range_self _)]
  dsimp only
  rw [hd]
  linarith [he j hj]

variable {N : ℕ} [NeZero N]

def carry (N : ℕ) (z : ℤ) : Axis :=
  if z < -(N:ℤ) then 0 else if z < 0 then 1 else 2

lemma carry_inj {x y : ℤ} (hx : -2*(N:ℤ) ≤ x ∧ x < N)
    (hy : -2*(N:ℤ) ≤ y ∧ y < N)
    (hc : carry N x = carry N y) (he : (x : ZMod N) = y) : x = y := by
  have hp : 0 < (N:ℤ) := by exact_mod_cast NeZero.pos N
  have q (z : ℤ) (h : -2*(N:ℤ) ≤ z ∧ z < N) :
      z / (N:ℤ) = ((carry N z).val:ℤ) - 2 := by
    have l := (Int.le_ediv_iff_mul_le hp).mpr h.1
    have r : z/(N:ℤ) < 1 := (Int.ediv_lt_iff_lt_mul hp).mpr (by linarith)
    unfold carry
    split
    · next hz =>
        have k : z/(N:ℤ) < -1 := (Int.ediv_lt_iff_lt_mul hp).mpr (by linarith)
        norm_num; omega
    · next hz =>
        have k : -1 ≤ z/(N:ℤ) := (Int.le_ediv_iff_mul_le hp).mpr (by linarith)
        split
        · next ht =>
            have m : z/(N:ℤ) < 0 := (Int.ediv_lt_iff_lt_mul hp).mpr (by linarith)
            norm_num; omega
        · next ht =>
            have m : 0 ≤ z/(N:ℤ) := (Int.le_ediv_iff_mul_le hp).mpr (by linarith)
            norm_num; omega
  have eq : x % (N:ℤ) = y % N := (ZMod.intCast_eq_intCast_iff x y N).mp he
  have h := Int.emod_add_mul_ediv x (N:ℤ)
  rw [eq,q x hx,hc,← q y hy,Int.emod_add_mul_ediv] at h
  exact h.symm

variable {J : Type} [Fintype J] {m : J → ℕ} {Y : Axis → I → ∀ j, ZMod (m j)}

theorem encode [∀ j, NeZero (m j)] (hc : Pairwise (Function.onFun Nat.Coprime m))
    (h : Balanced Y) :
    ∃ L : Axis → I → Unit → ℤ, Balanced L ∧
      (∀ i j a, L a i = L a j → Y a i = Y a j) ∧
      ∀ {T : Type} (X : Axis → I → T) (w : Axis → I → ℝ),
        (∀ a, Cost (X a) (Y a) (w a)) → ∀ a, Cost (X a) (L a) (fun i => w a i / 3) := by
  let N := ∏ j, m j
  have hN : 0 < N := prod_pos fun _ _ => NeZero.pos _
  have : NeZero N := ⟨hN.ne'⟩
  let e := ZMod.prodEquivPi m hc
  let b (a) (i) : ℤ := (e.symm (Y a i)).val
  let L : Axis → I → Unit → ℤ := fun a i _ => ![b 0 i,b 1 i,-(b 0 i+b 1 i)] a
  let g : (Unit → ℤ) → ∀ j, ZMod (m j) := fun t => e (t () : ZMod N)
  have hd (a i) : g (L a i) = Y a i := by
    have k (a) : e ((b a i : ℤ) : ZMod N) = Y a i := by
      unfold b
      rw [Int.cast_natCast,ZMod.natCast_zmod_val,e.apply_symm_apply]
    fin_cases a
    · exact k 0
    · exact k 1
    · change e (((-(b 0 i+b 1 i)) : ℤ) : ZMod N) = Y 2 i
      rw [Int.cast_neg, Int.cast_add,map_neg,map_add,k,k]
      exact (eq_neg_of_add_eq_zero_right (h i)).symm
  have hb (a i) : -2*(N:ℤ) ≤ L a i () ∧ L a i () < N := by
    have k (a) : 0 ≤ b a i ∧ b a i < N := by
      unfold b
      exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩
    have h₁ := k 0
    have h₂ := k 1
    fin_cases a <;> simp [L] <;> omega
  refine ⟨L,fun i => funext fun _ => add_neg_cancel _,fun i j a he =>
    (hd a i).symm.trans ((congrArg g he).trans (hd a j)),?_⟩
  intro T X w hw a
  apply (hw a).encode (l := fun t => carry N (t ())) (hd a)
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ he
  have hz : (L a i () : ZMod N) = L a j () := e.injective (congrArg Prod.snd he)
  exact funext fun v => carry_inj (hb a i) (hb a j) (congrArg Prod.fst he) hz

end Corners.Coding
