module

public import CompleteGraph.Tilt.Space

@[expose] public section

/-!
# Running a product comparison at variable weights

This is the soundness induction of FlowerProgram and FlowerSettle.
The original verifier, its instructions and the closed totals are
used without modification.
-/

namespace Shannon.Complete.Tilt
open Tensor Target Flower Flower.Wide Flower.Stream

open Flower.Wide.Product Flower.Wide.Parity

variable {p : Plan} {b : Book} {M : Frame b} {D : Space p.shape} {v : Prices}

structure Prepared (M : Frame b) (D : Space p.shape) (v : Prices) (r : ℝ) : Prop where
  site : ∀ i < p.size, ∀ d, Witness M D (.single i d) (v.site i d)
  block : ∀ i, Witness M D (p.block i) (v.block i)
  refund : M.L v.refund r⁻¹
  pos : 0 < r
  upper : ∀ a : Family, (a.info p.shape).live < 2^p.size →
    ∀ x, Region.Can M.V D.host a.Has x → x ≤ r

variable {r : ℝ}

lemma Prepared.extend (e : Prepared M D v r) (u : ℝ) : Prepared (M.extend u) D v r :=
  ⟨fun i hi d => (e.site i hi d).extend u,fun i => (e.block i).extend u,
    by rw [Frame.L,delta_extend]; exact e.refund.extend u,e.pos,e.upper⟩

lemma Prepared.finish (e : Prepared M D v r) {a : Family} {z : Quote}
    (h : Witness M D a z) (g : (a.info p.shape).live < 2^p.size) :
    M.L (z*v.refund) 1 := by
  obtain ⟨x,hx,k⟩ := h
  exact (k.mul e.refund).mono ((mul_inv_le_iff₀ e.pos).mpr (by
    rw [one_mul]; exact e.upper _ g _ hx))

theorem estimated {h : Families} {t : History Quote} (e : Prepared M D v r)
    (g : History.Paired (Witness M D) h t) (u k j : ℕ)
    (l : legal p h u j = true) :
    Witness M D (family p h u j) (estimate b v t u k j) := by
  match j with
  | 0 => exact Witness.unit
  | 1 => exact e.site _ (of_decide_eq_true l) _
  | 2 => exact e.block _
  | 3 => exact (g.get _).cross (g.get _) (of_decide_eq_true l)
  | j+4 => exact Witness.gate (gate j) _ _ k (fun i => g.get (ref u i)) l


variable {b : Book} {p : Plan} {D : Space p.shape} {v : Prices} {r : ℝ}

structure State (M : Frame b) (D : Space p.shape) (v : Prices) (r : ℝ)
    (h : Families) (s : Stack) : Prop where
  ready : Prepared M D v r
  paired : History.Paired (Witness M D) h s.history
  account : s.bill.Sound M.delta 0
  level : M.level = s.level

variable {M : Frame b} {h : Families} {s : Stack}

lemma State.step_ok (e : State M D v r h s) {u : ℕ} (l : legal p h u (op u) = true) :
    ∃ N : Frame b, N.delta.price = M.delta.price ∧
      State N D v r (advance p h u) (Product.step b v s u) := by
  let t := s.data.headD 0
  have good := estimated e.ready e.paired u (t%4096) (op u) l
  unfold Product.step
  dsimp only
  split
  · obtain ⟨w,hw,hb⟩ := good.save ((t >>> 12)%2^64) (t >>> 76)
    rw [e.level] at hw hb
    refine ⟨M.extend w,by rw [delta_extend]; rfl,e.ready.extend w,
      (e.paired.map fun _ _ z => z.extend w).push hw,?_,congrArg Nat.succ e.level⟩
    have f : s.bill.Sound (M.extend w).delta 0 := by
      rw [delta_extend]
      exact e.account.extend w
    exact (f.add hb).mono (add_zero _).le
  · exact ⟨M,rfl,e.ready,e.paired.push good,e.account,e.level⟩

lemma State.run (e : State M D v r h s) (l : List ℕ) (ok : verify p h l = true)
    (n t : ℕ) : (settle v n t (l.foldl (Product.step b v) s)).Sound M.delta 0 := by
  have f (y : Wallet) (hy : y.price = M.delta.price) :
      (settle v n t (l.foldl (Product.step b v) s)).Sound y 0 := by
    induction l generalizing h s M with
    | nil =>
      have w := e.ready.finish (e.paired.get 0) (of_decide_eq_true ok)
      exact Bill.Sound.close ((e.account.add (w.pay n t le_rfl)).mono (add_zero _).le) _ hy
    | cons u l ih =>
      rw [verify,Bool.and_eq_true] at ok
      obtain ⟨N,hn,g⟩ := e.step_ok ok.1
      exact ih g ok.2 (hy.trans hn.symm)
  exact f _ rfl

theorem evaluated (e : Prepared M D v r) (h : M.level = 0) (c : p.check = true)
    (n t : ℕ) (d : List ℕ) : (evaluate b p v n t d).Sound M.delta 0 :=
  State.run (s := start d) (h := History.nil .empty)
    ⟨e,History.Paired.nil Witness.empty,Bill.sound_zero,h⟩ p.program c n t

end Shannon.Complete.Tilt
