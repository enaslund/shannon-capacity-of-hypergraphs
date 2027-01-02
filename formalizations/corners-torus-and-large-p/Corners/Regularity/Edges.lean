module

public import Corners.Regularity.Reduction
public import Corners.Integer.Orbit
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-! # Encoding a pair by the three edges between its row, column and sum -/

@[expose] public section
noncomputable section
namespace Corners.Regularity
open Orbit Finset Sum3 SimpleGraph.TripartiteFromTriangles
open scoped Classical

abbrev Point (n : ℕ) := ↥(boxInt (2*n))
abbrev V (n : ℕ) := Point n ⊕ Point n ⊕ Point n

variable {n : ℕ} {A : Set (ℤ × ℤ)} {T : Type}

def pt (n : ℕ) (i : ℤ) : Point n :=
  if h : i ∈ boxInt (2*n) then ⟨i,h⟩ else ⟨0,by simp [boxInt]⟩
def X (n : ℕ) (i : ℤ) : V n := in₀ (pt n i)
def Y (n : ℕ) (i : ℤ) : V n := in₁ (pt n i)
def Z (n : ℕ) (i : ℤ) : V n := in₂ (pt n i)

def recover : V n × V n → ℤ × ℤ
  | (.inl a, .inr (.inl b)) => (a.val,b.val)
  | (.inl a, .inr (.inr c)) => (a.val,c.val-a.val)
  | (.inr (.inl b), .inr (.inr c)) => (c.val-b.val,b.val)
  | _ => (0,0)

def triples (A : Set (ℤ × ℤ)) (n : ℕ) :=
  univ.filter fun t : Point n × Point n × Point n =>
    (t.1.val,t.2.1.val) ∈ A ∧ t.2.2.val = t.1.val + t.2.1.val

def tag (k : ℤ → T) (l : T × T × T) : V n → Prop
  | .inl a => k a.val = l.1
  | .inr (.inl b) => k b.val = l.2.1
  | .inr (.inr c) => k c.val = l.2.2

/-- Run regularity separately at each triple of phase colors. -/
def graphAt (A : Set (ℤ × ℤ)) (n : ℕ) (k : ℤ → T) (l : T × T × T) : SimpleGraph (V n) where
  Adj u v := (graph (triples A n)).Adj u v ∧ tag k l u ∧ tag k l v
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma corner {k : ℤ → T} {l : T × T × T} {x y z : V n}
    (h : (graphAt A n k l).Adj x y) (g : (graphAt A n k l).Adj x z)
    (e : (graphAt A n k l).Adj y z) :
    ∃ a b j, (a,b) ∈ A ∧ (a+j,b) ∈ A ∧ (a,b+j) ∈ A ∧
      k a = l.1 ∧ k b = l.2.1 ∧ k (a+b+j) = l.2.2 := by
  obtain ⟨a,b,c,he,h₁,h₂,h₃⟩ := graph_triple h.1 g.1 e.1
  have ht (v : V n) (hv : v ∈ ({in₀ a,in₁ b,in₂ c} : Finset (V n))) : tag k l v := by
    rw [he,mem_insert,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact h.2.1
    · exact h.2.2
    · exact e.2.2
  obtain ⟨c',hc⟩ := Graph.in₀₁_iff.mp h₁
  obtain ⟨b',hb⟩ := Graph.in₀₂_iff.mp h₂
  obtain ⟨a',ha⟩ := Graph.in₁₂_iff.mp h₃
  simp only [triples,mem_filter,mem_univ,true_and] at ha hb hc
  refine ⟨a.val,b.val,c.val-a.val-b.val,hc.1,?_,?_,ht (in₀ a) (by simp),
    ht (in₁ b) (by simp),?_⟩
  · rw [show a.val+(c.val-a.val-b.val) = a'.val by linarith [ha.2]]
    exact ha.1
  · rw [show b.val+(c.val-a.val-b.val) = b'.val by linarith [hb.2]]
    exact hb.1
  · rw [show a.val+b.val+(c.val-a.val-b.val) = c.val by abel]
    exact ht (in₂ c) (by simp)

lemma point_eq (n : ℕ) (r : ℤ) (h : -(2*(n:ℤ)) ≤ r ∧ r ≤ 2*n) :
    (pt n r).val = r := by
  rw [pt,dite_eq_left (by rw [boxInt,mem_Icc]; omega)]

lemma three_edges {r s : ℤ} (h : (r,s) ∈ window A n) (k : ℤ → T) (l : T × T × T) :
    let x := X n r
    let y := Y n s
    let z := Z n (r+s)
    let G := graphAt A n k l
    (k r = l.1 → k s = l.2.1 → G.Adj x y) ∧
    (k r = l.1 → k (r+s) = l.2.2 → G.Adj x z) ∧
    (k s = l.2.1 → k (r+s) = l.2.2 → G.Adj y z) ∧
    recover (x,y) = (r,s) ∧ recover (x,z) = (r,s) ∧ recover (y,z) = (r,s) := by
  obtain ⟨h,hA⟩ := mem_filter.mp h
  simp only [mem_product,boxInt,mem_Icc] at h
  have hr := point_eq n r (by omega)
  have hs := point_eq n s (by omega)
  have ht := point_eq n (r+s) (by omega)
  have h₀ : (pt n r,pt n s,pt n (r+s)) ∈ triples A n := by simp [triples,hr,hs,ht,hA]
  refine ⟨fun a b => ⟨Rel.in₀₁ h₀,?_,?_⟩, fun a b => ⟨Rel.in₀₂ h₀,?_,?_⟩,
    fun a b => ⟨Rel.in₁₂ h₀,?_,?_⟩,?_⟩ <;>
    simp_all only [recover,tag,X,Y,Z,in₀,in₁,in₂,add_sub_cancel_left,
      add_sub_cancel_right,and_self]

end Corners.Regularity
