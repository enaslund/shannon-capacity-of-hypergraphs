module

public import Shannon.LossShape

@[expose] public section

namespace Shannon
open Set

theorem Bernstein.bounds {v : Exact → Exact → Exact} {f : ℝ → ℝ → ℝ} {l r : Exact}
    (ha : Bernstein.check (fun x y => v x y-l) = true)
    (hb : Bernstein.check (fun x y => r-v x y) = true)
    (hx : ∀ y, Deg 5 (fun x => f x y)) (hy : ∀ x, Deg 5 (f x))
    (he : ∀ a b, (v a b).real = f a.real b.real) {x y}
    (a : x ∈ Icc (0:ℝ) 1) (b : y ∈ Icc (0:ℝ) 1) : f x y ∈ Icc l.real r.real := by
  constructor
  · apply sub_nonneg.mp
    exact Bernstein.square (g := fun x y => f x y-l.real)
      ha (fun _ => (hx _).sub (Deg.const _)) (fun _ => (hy _).sub (Deg.const _))
      (fun x y => by rw [Exact.real_sub,he]) a b
  apply sub_nonneg.mp
  exact Bernstein.square (g := fun x y => r.real-f x y)
    hb (fun _ => (Deg.const _).sub (hx _)) (fun _ => (Deg.const _).sub (hy _))
    (fun x y => by rw [Exact.real_sub,he]) a b

namespace Row.Formula
open Exact Rebate

variable (R : Formula)

def grad (x z : Exact) :=
  let t := x+1/4
  R.a+R.e*t+z*(2*(R.b+R.f*t)+z*(3*(R.c+R.g*t)+z*(4*R.d)))

def cross (z : Exact) := z*(R.e+z*(R.f+z*R.g))
def u (x : Exact) := mix x (-1/2) (-1/20)
def v (x : Exact) := mix x (1/100) (34/100)

def smooth :=
  Bernstein.check (fun x z => R.poly (u x) (v z)-0) &&
  Bernstein.check (fun x z => 18/100-R.poly (u x) (v z)) &&
  Bernstein.check (fun x z => R.grad (u x) (v z)-5/100) &&
  Bernstein.check (fun x z => 15/10-R.grad (u x) (v z)) &&
  Bernstein.check (fun _ z => R.cross (v z)-(-8/100)) &&
  Bernstein.check (fun _ z => 8/100-R.cross (v z))

noncomputable section

def X (x : ℝ) := blend x (-0.5) (-0.05)
def Z (z : ℝ) := blend z 0.01 0.34

@[simp] lemma to_u (x) : (u x).real = X x.real := by norm_num [u,X]
@[simp] lemma to_v (x) : (v x).real = Z x.real := by norm_num [v,Z]

lemma grad_deg {x z : ℝ → ℝ} (h : Deg 1 x) (k : Deg 1 z) :
    Deg 5 (fun t => R.real.grad (x t) (z t)) := by
  have H := h.add (Deg.const (1/4))
  have hc := (((Deg.const R.c.real).add (H.scale R.g.real)).scale 3).add
    (k.times (4*R.d.real))
  have hb := (((Deg.const R.b.real).add (H.scale R.f.real)).scale 2).next.add (k.mul hc)
  have ha := ((Deg.const R.a.real).add (H.scale R.e.real)).next.next.add (k.mul hb)
  exact ha.next.next

theorem regular (h : R.smooth = true) : R.real.Regular := by
  simp only [smooth,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  have hx : Deg 1 X := Deg.segment _ _
  have hz : Deg 1 Z := Deg.segment _ _
  constructor
  · intro x hu z hv
    obtain ⟨t,ht,rfl⟩ := segment_of_mem hu
    obtain ⟨s,hs,rfl⟩ := segment_of_mem hv
    have hl := Bernstein.bounds (v := fun x z => R.poly (u x) (v z))
      (f := fun x z => R.real.poly (X x) (Z z)) a b
      (fun _ => (R.real.poly_deg hx (Deg.const _)).next)
      (fun _ => (R.real.poly_deg (Deg.const _) hz).next)
      (by intros; simp) ht hs
    norm_num [X,Z] at hl ⊢
    exact hl
  · intro x hu z hv
    obtain ⟨t,ht,rfl⟩ := segment_of_mem hu
    obtain ⟨s,hs,rfl⟩ := segment_of_mem hv
    have hl := Bernstein.bounds (v := fun x z => R.grad (u x) (v z))
      (f := fun x z => R.real.grad (X x) (Z z)) c d
      (fun _ => R.grad_deg hx (Deg.const _))
      (fun _ => R.grad_deg (Deg.const _) hz)
      (by intros; simp [grad,Rebate.grad,real,A,B,C]) ht hs
    norm_num [X,Z] at hl ⊢
    exact hl
  intro z hv
  obtain ⟨s,hs,rfl⟩ := segment_of_mem hv
  have h₁ := (Deg.const R.f.real).add (hz.times R.g.real)
  have h₂ := (Deg.const R.e.real).add (hz.mul h₁)
  have hl := Bernstein.bounds (v := fun _ z => R.cross (v z))
    (f := fun _ z => R.real.cross (Z z)) e f
    (fun _ => Deg.const _) (fun _ => (hz.mul h₂).next.next)
    (by intros; simp [cross,Rebate.cross,real]) hs hs
  norm_num [Z] at hl ⊢
  exact hl

end
end Row.Formula
end Shannon
