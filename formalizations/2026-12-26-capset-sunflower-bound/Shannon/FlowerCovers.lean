module

public import Shannon.FlowerBoard

@[expose] public section

/-!
# Quotient gates on a finite list of labels

The labels are a projection of the full product. The arithmetic
bound for each child is used on the indicated union of fibers. This
lets two readings of the same arm use unrelated lower estimates.
-/

namespace Shannon.Flower.Wide
open Tensor Region Adm.Partition

def Plate {b : Book} {α ι : Type} (M : Panel b) (D : Host α)
    (π : α → ι) (s : List ι) (q : Quote) :=
  Paid M D (fun x => π x ∈ s) q

namespace Plate
variable {b : Book} {M : Panel b} {α ι : Type} {D : Host α}
  {π : α → ι} {R : Weak ι} {s t u v : List ι} {a c d e : Quote}
  (pr : Projects D R π)

include pr in
lemma plus (x : Plate M D π s a) (y : Plate M D π t c)
    (ok : Checks R (split false) ![s,t]) : Plate M D π (s++t) (a+c) := by
  obtain ⟨m,h,k⟩ := x
  obtain ⟨n,g,l⟩ := y
  exact ⟨_,plus_cover pr ok h g,M.plus k l⟩

include pr in
lemma sun (j : ℕ) (x : Plate M D π s a) (y : Plate M D π t c)
    (ok : Checks R S2 ![s,t]) : Plate M D π (s++t) (b.sun j a c) := by
  obtain ⟨m,h,k⟩ := x
  obtain ⟨n,g,l⟩ := y
  exact ⟨_,sun_cover pr ok h g,M.sun j k l⟩

include pr in
lemma tri (j : ℕ) (x : Plate M D π s a) (y : Plate M D π t c)
    (z : Plate M D π u d) (ok : Checks R (Ak 2) ![s,t,u]) :
    Plate M D π (s++t++u) (b.tri j a c d) := by
  obtain ⟨m,h,k⟩ := x
  obtain ⟨n,g,l⟩ := y
  obtain ⟨r,f,o⟩ := z
  exact ⟨_,tri_cover pr ok h g f,M.tri j k l o⟩

include pr in
lemma corner (j : ℕ) (x : Plate M D π s a) (y : Plate M D π t c)
    (z : Plate M D π u d) (w : Plate M D π v e)
    (ok : Checks R Adm.evenRel ![s,t,u,v]) :
    Plate M D π (s++t++u++v) (b.corner j a c d e) := by
  obtain ⟨m,h,k⟩ := x
  obtain ⟨n,g,l⟩ := y
  obtain ⟨r,f,o⟩ := z
  obtain ⟨q,hq,jq⟩ := w
  exact ⟨_,quad_cover pr ok h g f hq,M.corner j k l o jq⟩

include pr in
lemma house (j : ℕ) (x : Plate M D π s a) (y : Plate M D π t c)
    (z : Plate M D π u d) (w : Plate M D π v e)
    (ok : Checks R Seeds.H ![s,t,u,v]) :
    Plate M D π (s++t++u++v) (b.house j a c d e) := by
  obtain ⟨m,h,k⟩ := x
  obtain ⟨n,g,l⟩ := y
  obtain ⟨r,f,o⟩ := z
  obtain ⟨q,hq,jq⟩ := w
  let U := ![s,t,u,v]
  refine ⟨_,?_,M.house j k l o jq⟩
  refine Can.gate Schedule.shell (P := fun i x => π x ∈ U i)
    (w := ![m,n,r,q]) ?_ ?_ ?_
  · intro i
    fin_cases i <;> assumption
  · intro i a h
    fin_cases i <;> simp only [U,List.mem_append] at h ⊢ <;> tauto
  · exact fun i j k x y z hx hy hz h => ok _ _ _ _ hx _ hy _ hz (pr _ _ _ h)

end Plate
end Shannon.Flower.Wide
