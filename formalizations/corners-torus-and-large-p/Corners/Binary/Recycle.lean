module

public import Corners.Coding.Types

/-! # Label recycling

The incoming label is added to the first block. Equal rows and columns propagate
forwards. Equality of the two incoming sums follows by induction from the tail.
-/

@[expose] public section
noncomputable section
namespace Corners.Binary
open Coding

variable {I G : Type} [AddCommGroup G] {x y a b : I → G}

def encode (x a : I → G) : (L : ℕ) → (Fin L → I) → G → (Fin (L+1) → G)
  | 0, _, c => fun _ => c
  | L+1, u, c => Fin.cons (c + x (u 0)) (encode x a L (Fin.tail u) (a (u 0)))

lemma readBlocks (hx : ∀ i j, x i = x j → a i = a j) (hy : ∀ i j, y i = y j → b i = b j)
    (h : ∀ i j k, x i = x k → y i = y j → a j + b j = a k + b k → i = j ∧ i = k)
    (L : ℕ) {u v w : Fin L → I} {c d f g r s : G}
    (hu : encode x a L u r = encode x a L w r) (hv : encode y b L u s = encode y b L v s)
    (hw : encode x a L v c + encode y b L v d = encode x a L w f + encode y b L w g) :
    u = v ∧ u = w ∧ c+d = f+g := by
  induction L generalizing c d f g r s with
  | zero => exact ⟨Subsingleton.elim ..,Subsingleton.elim ..,congrFun hw 0⟩
  | succ L ih =>
    simp only [encode] at hu hv hw
    have u₀ := add_left_cancel (by simpa using congrFun hu 0 : r + x (u 0) = r + x (w 0))
    have v₀ := add_left_cancel (by simpa using congrFun hv 0 : s + y (u 0) = s + y (v 0))
    rw [hx _ _ u₀] at hu
    rw [hy _ _ v₀] at hv
    obtain ⟨e₁,e₂,e₃⟩ := ih (u := Fin.tail u) (v := Fin.tail v) (w := Fin.tail w)
      (r := a (w 0)) (s := b (v 0)) (c := a (v 0)) (d := b (v 0)) (f := a (w 0)) (g := b (w 0))
      (funext fun i => by simpa using congrFun hu i.succ)
      (funext fun i => by simpa using congrFun hv i.succ)
      (funext fun i => by simpa using congrFun hw i.succ)
    obtain ⟨e,f'⟩ := h _ _ _ u₀ v₀ e₃
    refine ⟨funext (Fin.cases e (congrFun e₁)),funext (Fin.cases f' (congrFun e₂)),?_⟩
    have hs := congrFun hw 0
    simp only [Pi.add_apply,Fin.cons_zero,← e,← f'] at hs
    rwa [add_add_add_comm,add_add_add_comm f,add_left_inj] at hs

theorem recycle {K : Type} [Fintype K] [Nonempty K] [Fintype I] {p : ℕ} [NeZero p]
    {x y a b : I → K → ZMod p}
    (hx : ∀ i j, x i = x j → a i = a j) (hy : ∀ i j, y i = y j → b i = b j)
    (h : ∀ i j k, x i = x k → y i = y j → a j + b j = a k + b k → i = j ∧ i = k) :
    (Fintype.card I : ℝ) ≤ theta p ^ Fintype.card K := by
  have hp := theta_pos p
  apply drop_polynomial (by positivity) 0 (C := theta p ^ Fintype.card K)
  intro L _
  let e (z c : I → K → ZMod p) (u : Fin L → I) (k : Fin (L+1) × K) :=
    encode z c L u 0 k.1 k.2
  have he : Code (e x a) (e y b) := by
    intro u v w hu hv hw
    obtain ⟨h₁,h₂,_⟩ := readBlocks hx hy h L (u := u) (v := v) (w := w)
      (c := 0) (d := 0) (f := 0) (g := 0) (r := 0) (s := 0)
      (funext fun i => funext fun j => congrFun hu (i,j))
      (funext fun i => funext fun j => congrFun hv (i,j))
      (funext fun i => funext fun j => congrFun hw (i,j))
    exact ⟨h₁,h₂⟩
  have h' := code_bound he
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Nat.cast_pow,
    mul_comm (L+1),pow_mul,pow_succ'] at h'
  simpa only [pow_zero,mul_one] using h'

end Corners.Binary
