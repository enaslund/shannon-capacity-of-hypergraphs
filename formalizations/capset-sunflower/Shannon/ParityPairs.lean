module

public import Shannon.ParityPath
public import Shannon.ParityProgram
public import Shannon.AxialRows

@[expose] public section

/-!
# Combining translated parity classes after deleting one word

The first list of instructions builds the odd and even classes. The
second traces the word removed from the even class. Each instruction
in this list contains a 10-bit supporting line, a 6-bit pivot, a mark
bit and a reference to the common history. All three estimates must
end with the same sites and block count. We can then use them for
the six translated supports in `AxialRows`.
-/

namespace Shannon.Axial.Masks
open Tensor Target Tangent

variable (b : Book) (D : Table) (a : History Record)

def follow (s : Path) (i : ℕ) :=
  s.advance b D (a.get (i >>> 17)) ((i >>> 10) % 64) (i % 1024) (i.testBit 16)

def fromPath (r : Record) (s : Path) : Axes.State :=
  let p := r.x.price
  let q := s.entry.price
  ⟨D.price ^ r.x.level, p, p, p, q, q, r.y.price, N 1⟩

def finishPairs (r : Record) (s : Path) (pairs : List Axes.Round) :=
  if ready r && s.readyAt r && s.even then
    Axes.finish b (fromPath D r s) pairs * discount b D r.x.bits 63
  else N 1

def paired (steps route : List ℕ) (pairs : List Axes.Round) :=
  let a := replay b D steps
  finishPairs b D (a.get 0) (route.foldl (follow b D a) Path.blank) pairs

variable {b D a} {M : Market} {s : Path} {r : Record}

lemma follow_ok (h : a.Safe (Safe b M D)) (g : s.Safe b M D) (route : List ℕ) :
    (route.foldl (follow b D a) s).Safe b M D := by
  induction route generalizing s with
  | nil => exact g
  | cons i l ih => exact ih (g.advance (h.get _) _ _ _)

lemma finishPairs_ok (h : Safe b M D r) (g : s.Safe b M D) (pairs : List Axes.Round) :
    M.Valid b (finishPairs b D r s pairs) 1 := by
  unfold finishPairs
  split
  next e =>
    simp only [Bool.and_eq_true] at e
    obtain ⟨⟨hr, hs⟩, he⟩ := e
    obtain ⟨x, y, hx, hy, X, Y⟩ := h.read hr
    obtain ⟨L, d, hd, Z⟩ := g.read hr hs
    rw [he] at Z
    have t := Parity.Shift.beginPairs X Z Y
    let cost := Parity.bill M.V (board M D) (sites r.x.bits)
    have inv : M.Valid b (discount b D r.x.bits 63) cost⁻¹ := discount_ok b M D _ _
    have hp : 0 < cost := inv_pos.mp inv.pos
    have H : Axes.Sound b M cost (fromPath D r s) cost
        (Parity.Shift.arms (D.block.q ^ r.x.level) x d y) :=
      ⟨.limit t, center_ok b M D _, hx, hx, hx, hd, hd, hy, hp, M.unitRatio b hp⟩
    exact ((Axes.finish_ok b M pairs H).mul inv).mono (mul_inv_cancel₀ hp.ne').le
  · exact M.one b

theorem paired_ok (b : Book) (M : Market) (D : Table)
    (steps route : List ℕ)
    (pairs : List Axes.Round) : M.Valid b (paired b D steps route pairs) 1 := by
  have h := replay_safe b M D steps
  exact finishPairs_ok (h.get 0) (follow_ok h Path.safe_blank route) pairs

end Shannon.Axial.Masks
