module

public import Shannon.ParityPath
public import Shannon.ParityProgram
public import Shannon.AxialRows

@[expose] public section

/-!
# Paying for a translated terminal

A second list follows the word to be deleted. Each instruction
contains a 10-bit supporting line, a 6-bit pivot, a mark bit and
a reference to the common history. The two intact prices and the
punctured price must end on identical boards and block counts.
The usual six-arm checker then pays for the ordered pairs.
-/

namespace Shannon.Axial.Masks
open Tensor Target Tangent

variable (b : Book) (D : Table) (a : History Record)

def follow (s : Path) (i : ℕ) :=
  s.advance b D (a.get (i >>> 17)) ((i >>> 10)%64) (i%1024) (i.testBit 16)

def fromPath (r : Record) (s : Path) : Axes.State :=
  let p := r.x.price
  let q := s.entry.price
  ⟨D.price^r.x.level,p,p,p,q,q,r.y.price,N 1⟩

def finishPairs (r : Record) (s : Path) (pairs : List Axes.Round) :=
  if ready r && s.readyAt r && s.even then
    Axes.finish b (fromPath D r s) pairs * discount b D r.x.bits 32
  else N 1

def paired (l route : List ℕ) (pairs : List Axes.Round) :=
  let a := l.foldl (fun s u => s.push (execute b D s u)) (History.nil empty)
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
    obtain ⟨⟨hr,hs⟩,he⟩ := e
    obtain ⟨x,y,hx,hy,X,Y⟩ := h.read hr
    obtain ⟨L,d,hd,Z⟩ := g.read hr hs
    rw [he] at Z
    have t := Parity.Shift.beginPairs X Z Y
    let cost := Parity.bill M.V (board M D) (sites r.x.bits)
    have inv : M.Valid b (discount b D r.x.bits 32) cost⁻¹ := discount_ok b M D _ _
    have hp : 0 < cost := inv_pos.mp inv.pos
    have p : M.Valid b (N 1) (cost / cost) := by rw [div_self hp.ne']; exact M.one b
    have H : Axes.Sound b M cost (fromPath D r s) cost
        (Parity.Shift.arms (D.block.q^r.x.level) x d y) :=
      ⟨.limit t,center_ok b M D _,hx,hx,hx,hd,hd,hy,hp,p⟩
    exact ((Axes.finish_ok b M pairs H).mul inv).mono (mul_inv_cancel₀ hp.ne').le
  · exact M.one b

theorem paired_ok (b : Book) (M : Market) (D : Table) (l route : List ℕ)
    (pairs : List Axes.Round) : M.Valid b (paired b D l route pairs) 1 := by
  have h := (History.safe_nil (P := Safe b M D) Safe.empty).run (execute b D) execute_ok l
  exact finishPairs_ok (h.get 0) (follow_ok h Path.safe_blank route) pairs

end Shannon.Axial.Masks
