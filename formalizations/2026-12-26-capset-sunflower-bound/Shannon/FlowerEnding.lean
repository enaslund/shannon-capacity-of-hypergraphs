module

public import Shannon.FlowerStep
public import Shannon.AdmValTransfer

@[expose] public section

/-!
# Closing and paying for an interleaved product

A weak triple through the center reads the same letter on the other
two arms. This gives a three-letter quotation. For some products we
append a paid binary position before charging the result.
-/

namespace Shannon.Flower.Wide.Parity
open Tensor Region Adm.Partition Target

def index (t : Mark) (u : Grade) : Fin 3 :=
  if active u then if left t u then 1 else 2 else 0

def fit (t i : Mark) (u : Grade) : Prop :=
  if i = 0 then u = vacant else arm t (i == 2) u

instance (t i u) : Decidable (fit t i u) := by unfold fit; infer_instance

lemma agrees : ∀ t i u, fit t i u → index t u = i := by decide

lemma agree {t i j : Mark} {u v : Grade} (hi : fit t i u) (hj : fit t j v)
    (h : same u v) : i = j := by
  rw [← agrees _ _ _ hi,← agrees _ _ _ hj]
  simp only [index,active,left,odd,moved,h.1,h.2.1,h.2.2]
  rfl

def refunds (q : Table) (l : List ℕ) := l.foldr (fun i p => (q i).pay*p) (1 : Quote)

def close (b : Book) (k : ℕ) (tail : Option ℕ) (c y z : Quote) :=
  match tail with
  | none => b.tri k c y z
  | some j =>
    let t := b.atPoint j .bin 0
    let u := b.atPoint j .bin 1
    b.sun k (t*z) (t*c+u*y)

namespace World
variable {b : Book} {M : Panel b} {q : Table} {s : Area} {t : Mark} {c y z : Quote}
  (H : World M q)

theorem signed_bound {u v w : ℝ}
    (hc : Can M.V (H.board s) (fun x => grade q s x = vacant) u)
    (hy : Can M.V (H.board s) (fun x => arm t false (grade q s x)) v)
    (hz : Can M.V (H.board s) (fun x => arm t true (grade q s x)) w) :
    A M.V u v w ≤ ∏ i ∈ s, H.price i := by
  apply (H.budget s).bound (p := fun _ => True)
  refine Can.gate signed (P := fun i x => fit t i (grade q s x)) (w := ![u,v,w])
    ?_ (fun _ _ _ => trivial) ?_
  · intro i
    fin_cases i <;> assumption
  intro i j k x y z hx hy hz h
  by_cases a : i = 0
  · subst i
    exact .inr (.inr (.inl ⟨rfl,agree hy hz (H.related h hx)⟩))
  by_cases d : j = 0
  · subst j
    exact .inr (.inr (.inr (.inl ⟨rfl,(agree hz hx (H.related (H.rot h) hy)).symm⟩)))
  by_cases e : k = 0
  · subst k
    exact .inr (.inr (.inr (.inr ⟨rfl,agree hx hy (H.related (H.rot (H.rot h)) hz)⟩)))
  exact .inr (.inl ⟨a,d,e⟩)

lemma total (l : List ℕ) (hd : l.Nodup) :
    M.L (refunds q l) (∏ j ∈ l.toFinset, H.price j)⁻¹ := by
  induction l with
  | nil =>
    simp only [List.toFinset_nil,Finset.prod_empty,inv_one]
    exact M.one
  | cons j l ih =>
    obtain ⟨hj,hd⟩ := List.nodup_cons.mp hd
    rw [List.toFinset_cons,Finset.prod_insert (by simpa using hj),mul_inv]
    exact (H.refund j).mul (ih hd)

theorem settlement (m k : ℕ) (tail : Option ℕ)
    (hc : H.Center (bits m) c) (hy : H.Arm (bits m) t false y)
    (hz : H.Arm (bits m) t true z) :
    M.L (close b k tail c y z * refunds q m.bitIndices) 1 := by
  obtain ⟨u,hc,ec⟩ := hc
  obtain ⟨v,hy,ey⟩ := hy
  obtain ⟨w,hz,ez⟩ := hz
  have h := H.signed_bound hc hy hz
  have r : M.L (close b k tail c y z) (∏ i ∈ bits m, H.price i) := by
    cases tail with
    | none => exact (M.tri k ec ey ez).mono h
    | some j =>
      let x := M.x j .bin 0
      let y' := M.x j .bin 1
      have hx := M.point j .bin 0
      have hd := M.point j .bin 1
      have l := AdmVal.END M.V ec.nonneg ey.nonneg ez.nonneg hx.nonneg hd.nonneg
      have eq : S M.V x y' = 1 := by
        have e : (![x,y'] : Fin 2 → ℝ) = M.x j .bin := by funext i; fin_cases i <;> rfl
        exact (congrArg (ordered.price M.V) e).trans (M.law j .bin).unit
      have a := M.sun k (hx.mul ez) (M.plus (hx.mul ec) (hd.mul ey))
      have g : S M.V (x*w) (x*u+y'*v) ≤ S M.V (S M.V (x*w) (x*u+y'*v)) (y'*u) :=
        ordered.lower M.V ![_,y'*u] 0
      exact a.mono ((g.trans l).trans (by rw [show S M.V _ _ = 1 from eq,mul_one]; exact h))
  have p : 0 < ∏ j ∈ bits m, H.price j := Finset.prod_pos (fun j _ => H.pn j)
  exact (r.mul (H.total _ Nat.bitIndices_nodup)).mono (mul_inv_cancel₀ p.ne').le

end World
end Shannon.Flower.Wide.Parity
